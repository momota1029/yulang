//! Opt-in adapter for a renderer that emits one paragraph for each source
//! paragraph, in order. No substring search or assumption about glyph count.
use std::ops::Range;
use yu_core::{
    effect::nominal::syntax::yumark::{self, Leaf, Paragraph},
    typeset::pdf::Placement,
};

#[derive(serde::Serialize)]
pub struct Map {
    file: String,
    entries: Vec<Entry>,
    #[serde(skip)]
    origins: Vec<Origin>,
}

#[derive(serde::Serialize)]
struct Entry {
    source: Range<usize>,
    kind: &'static str,
    placement: Placement,
}

enum Origin {
    Literal(usize),
    Escaped { base: usize, dollars: Vec<usize> },
    Embedded(Range<usize>),
    Paragraph(Range<usize>),
}

impl Origin {
    fn locate(&self, bytes: Range<usize>) -> (Range<usize>, &'static str) {
        match self {
            Origin::Literal(base) => (base + bytes.start..base + bytes.end, "literal"),
            Origin::Escaped { base, dollars } => {
                // Both ends of a printed dollar map outside the two-byte
                // escape. Later clusters advance by the omitted slashes.
                let offset = |i| base + i + dollars.partition_point(|pos| *pos < i);
                (offset(bytes.start)..offset(bytes.end), "literal")
            }
            Origin::Embedded(span) => (span.clone(), "embedding"),
            Origin::Paragraph(span) => (span.clone(), "paragraph"),
        }
    }
}

impl Map {
    pub fn ordered(path: &str, text: &[String]) -> Result<Self, String> {
        let source = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        Ok(Self {
            file: path.to_owned(),
            entries: Vec::new(),
            origins: origins(&source, text)?,
        })
    }

    pub fn push(&mut self, placement: Placement) {
        let (source, kind) = self.origins[placement.paragraph].locate(placement.bytes.clone());
        self.entries.push(Entry {
            source,
            kind,
            placement,
        });
    }
}

fn origins(source: &str, text: &[String]) -> Result<Vec<Origin>, String> {
    let paragraphs = yumark::single_block(source.into())
        .map_err(|e| format!("{e:?}"))?
        .ok_or("expected exactly one block quotation")?;
    if paragraphs.len() != text.len() {
        return Err("expected one output per source paragraph".into());
    }
    let span = |leaf: &Leaf| match leaf {
        Leaf::Text { span, .. } => span.clone(),
        Leaf::Embedded(n) => n.text_range().into(),
    };
    paragraphs
        .into_iter()
        .zip(text)
        .enumerate()
        .map(|(i, (p, out))| match p {
            Paragraph::Standalone(n) => Ok(Origin::Embedded(n.text_range().into())),
            Paragraph::Inline(items) => match items.as_slice() {
                [Leaf::Text { value, span }] if value == out => {
                    if value.len() == span.len() {
                        return Ok(Origin::Literal(span.start));
                    }
                    let dollars = source[span.clone()]
                        .match_indices(r"\$")
                        .enumerate()
                        .map(|(lost, (at, _))| at - lost)
                        .collect();
                    Ok(Origin::Escaped {
                        base: span.start,
                        dollars,
                    })
                }
                [Leaf::Text { .. }] => Err(format!(
                    "literal paragraph {} differs from its source",
                    i + 1
                )),
                [first, .., last] => Ok(Origin::Paragraph(span(first).start..span(last).end)),
                _ => Err("invalid paragraph".into()),
            },
        })
        .collect()
}

#[test]
fn duplicates_and_generated_text_keep_distinct_sites() {
    let src = "-- doc\r\nmy d = '{猫\r\n\r\n猫\n\n\\title;\n\n値\\x;。}";
    let out = ["猫", "猫", "猫", "値42。"].map(str::to_owned);
    let origins = origins(src, &out).unwrap();
    let [
        Origin::Literal(a),
        Origin::Literal(b),
        Origin::Embedded(site),
        Origin::Paragraph(mixed),
    ] = origins.as_slice()
    else {
        panic!()
    };
    assert_eq!(*a, src.find('猫').unwrap());
    assert_eq!(*b, src.rfind('猫').unwrap());
    assert_eq!(&src[site.clone()], "\\title;");
    assert_eq!(&src[mixed.clone()], "値\\x;。");
}

#[test]
fn escaped_dollars_preserve_the_source_range_of_each_following_cluster() {
    let src = "...\n猫\\$山\\$雪\n";
    let m = origins(src, &["猫$山$雪".into()]).unwrap();
    for (bytes, expected) in [
        (0..3, "猫"),
        (3..4, r"\$"),
        (4..7, "山"),
        (7..8, r"\$"),
        (8..11, "雪"),
    ] {
        let (span, kind) = m[0].locate(bytes);
        assert_eq!(kind, "literal");
        assert_eq!(&src[span], expected);
    }
}
