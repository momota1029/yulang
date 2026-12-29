//! Make a standalone manuscript portable without reading auxiliary files.
//! Keep one standard LaTeX label per cited external destination. A missing
//! number stays missing, and bracketed bibliography text remains literal.
use super::{Index, Span, Tex, escape, text::label_key as key};
use std::{collections::BTreeMap, fmt::Write};

#[derive(Clone, Default)]
pub(super) struct Record {
    number: Option<String>,
    page: Option<String>,
}

pub(super) type Records = BTreeMap<String, Record>;

impl Index {
    pub(super) fn external_value(&mut self, s: &Span) -> Tex {
        let text = s.text.as_str();
        let (cmd, value) = if s.family == "tex-external-pageref" {
            ("pageref", text)
        } else if let Some(number) = text.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            ("eqref", number)
        } else {
            ("ref", text)
        };
        if s.name.is_empty()
            || value.is_empty()
            || value.len() > 180
            || !value
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b".:-+".contains(&b))
        {
            return escape(text);
        }
        let record = self.external.entry(s.name.into()).or_default();
        let field = if cmd == "pageref" {
            &mut record.page
        } else {
            &mut record.number
        };
        if field.as_deref().is_some_and(|old| old != value) {
            return Err(format!("conflicting external reference {:?}", s.name));
        }
        *field = Some(value.into());
        let i = self.references.len();
        self.references
            .push((s.name.into(), format!("tex-external-{cmd}")));
        Ok(format!("\0{i}\0"))
    }

    fn external_id(&self, name: &str) -> String {
        if self.labels.contains_key(name) {
            format!("yu:external:{}", key(name))
        } else {
            key(name)
        }
    }

    pub(super) fn external_command(&self, name: &str, cmd: &str) -> Tex {
        let id = self.external_id(name);
        // There is no hyperlink destination in this file.
        match cmd {
            "ref" => Ok(format!(r"\ref*{{{id}}}")),
            "pageref" => Ok(format!(r"\pageref*{{{id}}}")),
            "eqref" => Ok(format!(r"\eqref{{{id}}}")),
            _ => Err("invalid external reference".into()),
        }
    }

    pub(super) fn external_labels(&self, preamble: &mut String) {
        if !self.external.is_empty() {
            preamble.push_str("% External references (standalone copy)\n");
        }
        for (name, record) in &self.external {
            let id = self.external_id(name);
            let number = record.number.as_deref().unwrap_or("??");
            let page = record.page.as_deref().unwrap_or("??");
            writeln!(
                preamble,
                r"\newlabel{{{id}}}{{{{{number}}}{{{page}}}{{}}{{}}{{}}}}"
            )
            .unwrap();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::export;

    #[test]
    fn external_references_share_a_record_but_not_a_local_label() {
        let tex = export(concat!(
            "text 1 tex-external-ref\npaper:thm\n|A.2\n",
            "text 1 tex-external-ref\npaper:thm\n|(A.2)\n",
            "text 1 tex-external-pageref\npaper:thm\n|19\n",
            "text 1 tex-external-ref\nbib\n|[1]\n",
            "text 1 tex-external-ref\nsec\n|5\n",
            "section 1 section\nsec\n|Local\n",
        ))
        .unwrap();
        assert_eq!(
            tex.matches(r"\newlabel{paper:thm}{{A.2}{19}{}{}{}}")
                .count(),
            1
        );
        assert!(tex.contains(r"\ref*{paper:thm}"));
        assert!(tex.contains(r"\eqref{paper:thm}"));
        assert!(tex.contains(r"\pageref*{paper:thm}"));
        assert!(tex.contains(r"\ref*{yu:external:sec}"));
        assert!(tex.contains(r"\label{sec}"));
        assert!(tex.contains("[1]") && !tex.contains(r"\newlabel{bib}"));
        let forged = export("text 1 tex-external-ref\nk\n|1}\\input{z}\n").unwrap();
        assert!(!forged.contains(r"\input{z}") && !forged.contains(r"\newlabel{k}"));
        assert!(
            export("text 1 tex-external-ref\nk\n|3\ntext 1 tex-external-ref\nk\n|4\n").is_err()
        );
    }
}
