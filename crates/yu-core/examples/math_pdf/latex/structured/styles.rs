//! Only declarative amsthm styles cross the manuscript boundary. Never
//! interpolate an arbitrary control sequence or length into the preamble.
use super::{BTreeMap, Write};

#[derive(Default)]
pub(super) struct Styles(BTreeMap<String, Design>);

#[derive(PartialEq)]
struct Design {
    above: u16,
    below: u16,
    gap: u16,
    mark: String,
    body: &'static str,
}

fn length(v: &str) -> Result<u16, String> {
    v.parse::<u16>()
        .ok()
        .filter(|v| *v <= 12000)
        .ok_or_else(|| "invalid theorem style spacing".into())
}

impl Styles {
    pub(super) fn punctuation(&self) -> impl Iterator<Item = char> + '_ {
        self.0.values().flat_map(|style| style.mark.chars())
    }

    pub(super) fn resolve(&mut self, style: &str) -> Result<String, String> {
        let Some(fields) = style.strip_prefix("style ") else {
            return Ok(match style {
                "definition" | "remark" => style,
                _ => "plain",
            }
            .to_owned());
        };
        let parts = fields.split(' ').collect::<Vec<_>>();
        let [name, above, below, gap, mark, shape] = parts[..] else {
            return Err("invalid theorem style".into());
        };
        if name.is_empty()
            || name.len() > 48
            || !name.as_bytes()[0].is_ascii_alphabetic()
            || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-')
            || matches!(name, "plain" | "definition" | "remark")
        {
            return Err("invalid theorem style name".into());
        }
        let design = Design {
            above: length(above)?,
            below: length(below)?,
            gap: length(gap)?,
            mark: match mark {
                "none" => "",
                "．" | "." | "。" | ":" | "：" => mark,
                _ => return Err("invalid theorem punctuation".into()),
            }
            .into(),
            body: match shape {
                "italic" => r"\itshape",
                "upright" => r"\normalfont",
                _ => return Err("invalid theorem body font".into()),
            },
        };
        if self.0.get(name).is_some_and(|other| *other != design) {
            return Err(format!("conflicting theorem styles for {name}"));
        }
        self.0.insert(name.to_owned(), design);
        Ok(name.to_owned())
    }

    pub(super) fn declare(&self, out: &mut String) {
        let em = |v| f64::from(v) / 1000.;
        for (name, d) in &self.0 {
            writeln!(out, r"\newtheoremstyle{{{name}}}{{{}em}}{{{}em}}{{{}}}{{}}{{\bfseries}}{{{}}}{{{}em}}{{}}",
                em(d.above), em(d.below), d.body, d.mark, em(d.gap)).unwrap();
        }
    }
}

#[test]
fn reject_ambiguous_declarations_and_untrusted_style_fields() {
    let mut styles = Styles::default();
    let ok = "style passage 800 500 500 ． upright";
    assert_eq!(styles.resolve(ok).unwrap(), "passage");
    assert!(styles.resolve(ok).is_ok());
    for (field, value) in [
        ("passage", r"\input{path}"),
        ("passage", "plain"),
        ("800", "-1"),
        ("500", "13000"),
        ("800", "900"),
        ("．", r"\fi"),
        ("upright", "unknown"),
    ] {
        assert!(styles.resolve(&ok.replace(field, value)).is_err());
    }
    let mut preamble = String::new();
    styles.declare(&mut preamble);
    assert_eq!(preamble.lines().count(), 1);
}
