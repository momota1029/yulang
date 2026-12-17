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
    Embedded(Range<usize>),
    Paragraph(Range<usize>),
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
        let (source, kind) = match &self.origins[placement.paragraph] {
            Origin::Literal(base) => (
                base + placement.bytes.start..base + placement.bytes.end,
                "literal",
            ),
            Origin::Embedded(span) => (span.clone(), "embedding"),
            Origin::Paragraph(span) => (span.clone(), "paragraph"),
        };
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
                [Leaf::Text { value, span }] if value == out => Ok(Origin::Literal(span.start)),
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
