//! Shape literal text once for each available body face. Failure in a
//! face is local to that lookup, so unused alternatives require no glyphs.
use krilla::text::Font;
use std::collections::BTreeSet;
use yu_core::typeset::pdf::FormulaText;

#[derive(Default)]
pub struct Texts {
    pub bodies: Vec<Vec<u8>>,
    pub runs: Vec<(Font, String, FormulaText)>,
}

impl Texts {
    pub fn prepare(
        &mut self,
        args: &mut Vec<String>,
        strings: BTreeSet<String>,
    ) -> Result<(), String> {
        if strings.is_empty() || self.bodies.is_empty() {
            return Ok(());
        }
        let mut entries = Vec::new();
        for (slot, bytes) in self.bodies.iter().enumerate() {
            let font = Font::new(bytes.clone().into(), 0).ok_or("invalid body font")?;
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
                    self.runs.len(),
                    run.width,
                    run.up,
                    run.down
                ));
                self.runs.push((font.clone(), text.clone(), run));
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
        Ok(())
    }
}
