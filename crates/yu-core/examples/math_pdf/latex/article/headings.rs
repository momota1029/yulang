//! One declaration per named heading. Its depth belongs to each use, so
//! a shared format can provide nested PDF bookmarks without changing the
//! class's section counters or adding entries to the table of contents.
use super::super::super::scene::bookmarks::Settings;
use super::super::text;
use std::{collections::BTreeMap, fmt::Write};
use yu_core::typeset::pdf::mixed::japanese::imported::{HeadingStyle, heading_style};

#[derive(Default)]
pub(in super::super) struct Headings {
    styles: BTreeMap<String, HeadingStyle>,
    pub(in super::super) settings: Option<Settings>,
    pub(in super::super) resets_counters: bool,
    targets: usize,
}

fn ex(n: u16) -> String {
    format!("{}ex", f64::from(n) / 1000.)
}

impl Headings {
    pub(in super::super) fn use_style<'a>(
        &mut self,
        value: &'a str,
    ) -> Result<(&'a str, u8), String> {
        let (name, level, style) = heading_style(value)?;
        if let Some(original) = self.styles.get(name) {
            if *original != style {
                return Err(format!("conflicting heading style {name}"));
            }
        } else {
            self.styles.insert(name.to_owned(), style);
        }
        Ok((name, level))
    }

    pub(in super::super) fn needs_space(&self) -> bool {
        self.styles.values().any(|style| style.keep != 0)
    }

    pub(in super::super) fn bookmark(
        &mut self,
        entry: Option<(i8, &str)>,
        title: &str,
        out: &mut String,
    ) -> Result<(), String> {
        if let Some((level, short)) = entry {
            let text = if short.is_empty() {
                title
            } else {
                &text::heading(short)?
            };
            self.targets += 1;
            writeln!(
                out,
                r"\pdfbookmark[{level}]{{{text}}}{{heading-{}}}",
                self.targets
            )
            .unwrap();
        }
        Ok(())
    }

    pub(in super::super) fn declare(&self, out: &mut String) {
        // Repeated section numbers are intentional in excerpts. Give the
        // two occurrences distinct destinations, even with identical text.
        if self.resets_counters {
            out.push_str("\\hypersetup{hypertexnames=false}\n");
        }
        if let Some(s) = self.settings {
            let mut opts = vec![
                format!("bookmarksnumbered={}", s.numbered),
                format!("bookmarksdepth={}", s.depth),
            ];
            if s.open >= 0 {
                opts.push("bookmarksopen=true".into());
                opts.push(format!("bookmarksopenlevel={}", s.open));
            }
            writeln!(out, r"\hypersetup{{{}}}", opts.join(",")).unwrap();
        }
        if !self.styles.is_empty() || self.targets > 0 {
            out.push_str("\\usepackage{bookmark}\n");
        }
        if self.styles.is_empty() {
            return;
        }
        out.push_str("\\makeatletter\n");
        for (name, style) in &self.styles {
            let mut above = ex(style.above);
            if style.stretch > 0 {
                write!(above, " plus {}", ex(style.stretch)).unwrap();
            }
            if style.shrink > 0 {
                write!(above, " minus {}", ex(style.shrink)).unwrap();
            }
            let below = ex(style.below);
            let size = if style.large { "large" } else { "normalsize" };
            writeln!(out, "\\newcommand{{\\{name}}}[2]{{%").unwrap();
            if style.keep != 0 {
                writeln!(out, r"  \par\needspace{{{}\baselineskip}}%", style.keep).unwrap();
            }
            writeln!(out, r"  \@startsection{{{name}}}{{#1}}{{\z@}}%").unwrap();
            writeln!(
                out,
                r"    {{{above}}}{{{below}}}{{\normalfont\{size}\bfseries}}*{{#2}}%"
            )
            .unwrap();
            out.push_str("  \\bookmark[level=#1,depth=8,dest=\\@currentHref]{#2}%\n}\n");
        }
        out.push_str("\\makeatother\n");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heading_depth_can_change_without_redeclaring_the_format() {
        let mut names = Headings::default();
        let first = "topic 4 normal 4 1600 500 400 200";
        names.use_style(first).unwrap();
        names
            .use_style(&first.replace("4 normal", "5 normal"))
            .unwrap();
        let mut out = String::new();
        names.declare(&mut out);
        assert_eq!(out.matches(r"\newcommand{\topic}").count(), 1);
        assert!(out.contains("1.6ex plus 0.4ex minus 0.2ex"));
        assert!(out.contains(r"\needspace{4\baselineskip}"));
        assert!(names.use_style(&first.replace("normal", "large")).is_err());
    }
}
