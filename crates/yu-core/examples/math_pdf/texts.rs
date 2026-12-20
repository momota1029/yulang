//! Shape literal text once for each available body face. Failure in a
//! face is local to that lookup, so unused alternatives require no glyphs.
use rustybuzz::ttf_parser::{Face, name_id};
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

pub(super) fn english_article(commands: &str) -> bool {
    commands.lines().next() == Some("english-article")
}

// The order is shared by native publishers, the editor and the Wasm
// constructor extension. Seven user-supplied faces need not be this set.
pub(super) const ROMAN: [(&str, &str); 5] = [
    ("lmroman10-regular.otf", "LMRoman10-Regular"),
    ("lmroman10-bold.otf", "LMRoman10-Bold"),
    ("lmroman8-regular.otf", "LMRoman8-Regular"),
    ("lmromancaps10-regular.otf", "LMRomanCaps10-Regular"),
    ("lmroman7-regular.otf", "LMRoman7-Regular"),
];

pub(super) fn has_roman(bodies: &[impl AsRef<[u8]>]) -> bool {
    bodies.len() == 2 + ROMAN.len() && roman_faces(&bodies[2..])
}

pub(super) fn roman_faces(faces: &[impl AsRef<[u8]>]) -> bool {
    faces.len() == ROMAN.len()
        && faces.iter().zip(ROMAN).all(|(data, (_, expected))| {
            let Ok(face) = Face::parse(data.as_ref(), 0) else {
                return false;
            };
            face.names().into_iter().any(|name| {
                name.name_id == name_id::POST_SCRIPT_NAME
                    && if name.is_unicode() {
                        name.name
                            .iter()
                            .copied()
                            .eq(expected.bytes().flat_map(|b| [0, b]))
                    } else {
                        name.name == expected.as_bytes()
                    }
            })
        })
}

#[cfg(test)]
mod tests {
    #[test]
    fn only_the_class_header_enables_optional_fonts() {
        assert!(super::english_article(
            "english-article\nlanguage-start en\n"
        ));
        assert!(!super::english_article("language-start en\n"));
        assert!(!super::english_article("paragraph\ntext english-article\n"));
    }

    #[test]
    fn arbitrary_extra_faces_are_not_roman() {
        assert!(!super::has_roman(&[b"font"; 2]));
        assert!(!super::has_roman(&[b"font"; 7]));
    }
}
