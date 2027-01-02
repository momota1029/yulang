//! Document-wide theorem counters and the equation sequences they own.
use super::{BTreeMap, Span, Structure, Write};

impl Structure {
    pub(in super::super) fn counter_setting(&mut self, part: &Span) -> Result<(), String> {
        let series = part.name;
        if series.is_empty()
            || series
                .chars()
                .any(|c| c == '@' || c.is_whitespace() || c.is_control())
        {
            return Err("invalid theorem counter name".into());
        }
        if self
            .statements
            .iter()
            .any(|s| s.series().strip_prefix("texdoc-") == Some(series))
        {
            return Err(format!(
                "configure theorem counter {series} before its first use"
            ));
        }
        if part.family == "counter-prefix" {
            let prefix = &part.text;
            if prefix.is_empty() || !prefix.bytes().all(|c| c.is_ascii_alphabetic()) {
                return Err("expected letters for theorem counter prefix".into());
            }
            if self
                .counter_prefixes
                .insert(series.into(), prefix.clone())
                .is_some()
            {
                return Err(format!("duplicate prefix for theorem counter {series}"));
            }
        } else if !part.text.is_empty() || self.equation_within.replace(series.into()).is_some() {
            return Err("invalid or duplicate equation counter owner".into());
        }
        Ok(())
    }

    // aliascnt copies the owner's number format at declaration time.
    // Only the generated owner name may appear in TeX control words.
    pub(super) fn declare_counter(&self, out: &mut String, series: &str, owner: &str) {
        if let Some(prefix) = self.counter_prefixes.get(series) {
            writeln!(
                out,
                r"\renewcommand{{\the{owner}}}{{{prefix}\arabic{{{owner}}}}}"
            )
            .unwrap();
        }
        if self.equation_within.as_deref() == Some(series) {
            writeln!(out, r"\numberwithin{{equation}}{{{owner}}}").unwrap();
        }
    }

    pub(super) fn check_counters(&self, owners: &BTreeMap<&str, &String>) -> Result<(), String> {
        for series in self.counter_prefixes.keys().chain(&self.equation_within) {
            if !owners.contains_key(format!("texdoc-{series}").as_str()) {
                return Err(format!("unknown document theorem counter {series}"));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::export;

    const PAGE: &str = concat!(
        "paper 1 layout\njs-v1 class=article unit=10 em=10 zw=9.25 left=54 even=128 top=100 ",
        "width=400 height=620 leading=16 indent=9.25 open=1 cover=true equations=document\n|595 842\n",
    );
    const WITHIN: &str = "statement-end 1 equation-within\nmain-series\n|\n";
    const PREFIX: &str = "statement-end 1 counter-prefix\nmain-series\n|Pr\n";
    const BODY: &str = concat!(
        "theorem-start 1 texdoc-main-series\nprop\n|Proposition\n",
        "theorem-info 1 plain\n\n|\nparagraph 1 \n\n|\ntext 1 \n\n|First.\ntheorem-end 1 \n\n|\n",
        "theorem-start 1 texdoc-main-series\nthm\n|Theorem\n",
        "theorem-info 1 plain\n\n|\nparagraph 1 \n\n|\ntext 1 \n\n|Next.\ntheorem-end 1 \n\n|\n",
    );

    #[test]
    fn equation_parent_is_the_generated_owner_even_if_another_title_appears_first() {
        let refs = concat!(
            "statement-end 1 layout\nref-name main-series\titem\titems\n|\n",
            "paragraph 1 \n\n|\nauto-ref 1 Cref\n\n|prop\n",
        );
        let tex = export(&format!("{PAGE}{WITHIN}{PREFIX}{refs}{BODY}")).unwrap();
        assert!(
            tex.contains(
                r"\newtheorem{theorem}{Theorem}
\renewcommand{\thetheorem}{Pr\arabic{theorem}}
\numberwithin{equation}{theorem}
\newtheorem{proposition}[theorem]{Proposition}"
            ),
            "{tex}"
        );
        assert!(tex.contains(r"\crefname{theorem}{item}{items}"));
        assert!(tex.contains(r"\Cref{prop}"));
        assert_eq!(tex.matches(r"\numberwithin{equation}").count(), 1);
        assert!(!tex.contains("main-series"));
    }

    #[test]
    fn prefixes_precede_alias_copies_and_work_independently_of_equation_scope() {
        let aliases = BODY
            .replace("series\nprop", "series@claim\nprop")
            .replace("series\nthm", "series@result\nthm");
        let tex = export(&format!("{PAGE}{PREFIX}{aliases}")).unwrap();
        assert!(
            tex.contains(
                r"\renewcommand{\thetheorem}{Pr\arabic{theorem}}
\newaliascnt{proposition}{theorem}"
            ),
            "{tex}"
        );
        assert!(!tex.contains(r"\numberwithin{equation}"));
        let appendix = "statement-end 1 tex-appendix\nja-short\n|\n";
        let tex = export(&format!("{PAGE}{WITHIN}{BODY}{appendix}")).unwrap();
        assert!(tex.contains(r"\numberwithin{equation}{theorem}"));
        assert!(!tex.contains(r"\renewcommand{\thetheorem}"));
        assert!(!tex.contains(r"\renewcommand{\theequation}"));
    }

    #[test]
    fn reject_invalid_duplicate_and_missing_counter_declarations() {
        for settings in [
            PREFIX.replace("|Pr", r"|\input{file}"),
            PREFIX.replace("|Pr", "|"),
            PREFIX.replace("main-series", "main-series@claim"),
            WITHIN.replace("main-series", "unknown"),
            WITHIN.replace("|\n", "|extra\n"),
            format!("{WITHIN}{WITHIN}"),
            format!("{PREFIX}{PREFIX}"),
        ] {
            assert!(
                export(&format!("{PAGE}{settings}{BODY}")).is_err(),
                "{settings}"
            );
        }
        assert!(export(&format!("{PAGE}{BODY}{PREFIX}")).is_err());
        let scoped = BODY.replace("texdoc-", "texsec-");
        assert!(export(&format!("{PAGE}{PREFIX}{scoped}")).is_err());
    }
}
