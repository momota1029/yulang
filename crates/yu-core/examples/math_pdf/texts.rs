//! Shape literal text once for each available body face. Failure in a
//! face is local to that lookup, so unused alternatives require no glyphs.
use std::collections::BTreeSet;
use yu_core::typeset::pdf::FormulaText;

#[derive(Default)]
pub struct Texts {
    pub runs: Vec<(usize, String, FormulaText)>,
}

impl Texts {
    pub fn prepare<'a>(
        bodies: impl Iterator<Item = &'a [u8]>,
        args: &mut Vec<String>,
        strings: BTreeSet<String>,
    ) -> Self {
        let mut result = Self::default();
        if strings.is_empty() {
            return result;
        }
        let mut entries = Vec::new();
        for (slot, bytes) in bodies.enumerate() {
            for text in &strings {
                let Ok(run) = FormulaText::measure(bytes, text) else {
                    continue;
                };
                let key = text
                    .replace('&', "&amp;")
                    .replace('<', "&lt;")
                    .replace('>', "&gt;");
                // A raw '<' and a line break cannot occur in the XML token.
                entries.push(format!(
                    "{slot}:{key}<{} {} {} {}",
                    result.runs.len(),
                    run.width,
                    run.up,
                    run.down
                ));
                result.runs.push((slot, text.clone(), run));
            }
        }
        entries.sort_unstable_by(|a, b| {
            a.split_once('<')
                .unwrap()
                .0
                .cmp(b.split_once('<').unwrap().0)
        });
        if !entries.is_empty() {
            args.splice(1..1, ["--mtext".into(), entries.join("\n")]);
        }
        result
    }
}
