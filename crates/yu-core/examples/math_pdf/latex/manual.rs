//! Author-ordered lists. Only a reference_list or reference_section makes
//! a bibliography. A standalone bibitem stays an ordinary inline target.
use super::{ArticlePage, Class, Index, Span, escape, key};
use std::fmt::Write;
use yu_core::typeset::pdf::mixed::japanese::BibliographyGap;

pub(super) fn id(name: &str) -> String {
    key(name.strip_prefix("bib-").unwrap_or(name))
}

#[derive(Default)]
pub(super) struct List {
    active: bool,
    next: usize,
}

fn entry(part: &Span<'_>) -> bool {
    part.kind == "caption" && part.family == "tex-bib"
}

fn text(part: &Span<'_>, value: &str) -> bool {
    part.kind == "text" && part.text == value
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Style {
    Labels,
    AuthorYear,
    AuthorYearSquare,
}

impl Style {
    fn parse(name: &str) -> Option<Self> {
        match name {
            "beamer" => Some(Self::Labels),
            "author-year" => Some(Self::AuthorYear),
            "author-year-square" => Some(Self::AuthorYearSquare),
            _ => None,
        }
    }

    pub(super) fn preamble(self) -> &'static str {
        match self {
            Self::Labels => "",
            Self::AuthorYear => "\n\\usepackage[round]{natbib}\n",
            Self::AuthorYearSquare => {
                "\n\\usepackage[round]{natbib}\n\\bibpunct{[}{]}{,}{a}{}{,}\n"
            }
        }
    }
}

/// Collect the whole presentation before writing a frame. A citation
/// generally precedes the frame with its bibliography.
pub(super) fn slide_entries(spans: &[Span], index: &mut Index) -> Result<(), String> {
    let mut active = false;
    for part in spans {
        match part.kind {
            "references-start" => {
                let next = Style::parse(part.family);
                active = next.is_some();
                if active {
                    if index.beamer_cites.is_some() && index.beamer_cites != next {
                        return Err("conflicting Beamer citation styles".into());
                    }
                    index.beamer_cites = next;
                }
            }
            "references-end" => active = false,
            _ if active && entry(part) => {
                index.beamer_bib.insert(part.name.to_owned());
            }
            _ => (),
        }
    }
    Ok(())
}

/// Collapse a complete bracketed group emitted by citation(s). A bare
/// bibref, rich locator or unregistered key keeps its inline spelling.
pub(super) fn slide_citation(
    first: &Span,
    rest: &mut &[Span],
    index: &Index,
) -> Result<Option<String>, String> {
    let natbib = matches!(
        index.beamer_cites,
        Some(Style::AuthorYear | Style::AuthorYearSquare)
    );
    if natbib
        && first.kind == "ref"
        && first.family == "tex-bib"
        && index.beamer_bib.contains(first.name)
    {
        let key = id(first.name);
        return Ok(match first.text.as_ref() {
            "author" => Some(format!("\\citeauthor{{{key}}}")),
            "byline" => Some(format!("[\\citeauthor{{{key}}}]")),
            "year" => Some(format!("\\citeyear{{{key}}}")),
            _ => None,
        });
    }
    if index.beamer_bib.is_empty() || !text(first, "[") {
        return Ok(None);
    }
    let command = if natbib && first.family == "citep" {
        "citep"
    } else {
        "cite"
    };
    let mut names = Vec::new();
    let mut cursor = *rest;
    while let [target, after, tail @ ..] = cursor {
        if target.kind != "ref"
            || target.family != "tex-bib"
            || !index.beamer_bib.contains(target.name)
        {
            return Ok(None);
        }
        names.push(id(target.name));
        if text(after, "]") {
            *rest = tail;
            return Ok(Some(format!("\\{command}{{{}}}", names.join(","))));
        }
        // The inline reader may coalesce the comma with its locator.
        if after.kind != "text" {
            break;
        }
        let Some(suffix) = after.text.strip_prefix(',') else {
            break;
        };
        if suffix.trim().is_empty() && tail.first().is_some_and(|s| s.family == "tex-bib") {
            cursor = tail;
            continue;
        }
        if suffix.contains(['[', ']', '\n']) {
            break;
        }
        let mut note = suffix.to_owned();
        for (i, p) in tail.iter().take(24).enumerate() {
            if text(p, "]") && !note.is_empty() {
                let locator = escape(note.trim())?;
                *rest = &tail[i + 1..];
                return Ok(Some(format!(
                    "\\{command}[{locator}]{{{}}}",
                    names.join(",")
                )));
            }
            if p.kind != "text" || p.text.contains(['[', ']', '\n']) {
                break;
            }
            note.push_str(&p.text);
        }
        break;
    }
    Ok(None)
}

impl List {
    pub(super) fn collect(spans: &[Span], index: &mut Index) -> Result<Self, String> {
        let mut inside = false;
        for s in spans {
            match s.kind {
                "references-start" if !inside => inside = true,
                "references-end" if inside => inside = false,
                "references-start" | "references-end" => {
                    return Err("invalid bibliography nesting".into());
                }
                _ if inside && entry(s) => {
                    if s.name.is_empty()
                        || s.name == "bib-"
                        || !index.manual.insert(s.name.to_owned())
                    {
                        return Err("invalid or repeated manual bibliography key".into());
                    }
                }
                _ => (),
            }
        }
        if inside {
            return Err("unclosed bibliography".into());
        }
        Ok(Self::default())
    }

    pub(super) fn write(
        &mut self,
        part: &Span,
        rest: &mut &[Span],
        page: Option<&ArticlePage>,
        index: &mut Index,
        out: &mut String,
    ) -> Result<bool, String> {
        match part.kind {
            "references-start" => {
                self.active = true;
                self.next = 1;
                let widest = rest
                    .iter()
                    .take_while(|s| s.kind != "references-end")
                    .filter(|s| entry(s))
                    .max_by_key(|s| s.text.chars().count())
                    .ok_or("empty manual bibliography")?;
                let heading = if page.is_some_and(|p| p.class != Class::Article) {
                    "bibname"
                } else {
                    "refname"
                };
                writeln!(out, "\n\\begingroup").unwrap();
                if let Some(style) = Style::parse(part.family) {
                    let sample = if part.text.is_empty() {
                        &widest.text
                    } else {
                        &part.text
                    };
                    let gap = part
                        .name
                        .parse::<f64>()
                        .ok()
                        .filter(|v| (0.0..=12.).contains(v))
                        .ok_or("invalid bibliography item separation")?;
                    if style == Style::Labels {
                        writeln!(out, r"\setbeamertemplate{{bibliography item}}[text]").unwrap();
                    }
                    writeln!(out, r"\begin{{thebibliography}}{{{}}}", escape(sample)?).unwrap();
                    if gap > 0. {
                        writeln!(out, r"\setlength{{\itemsep}}{{{gap}ex}}").unwrap();
                    }
                    return Ok(true);
                }
                if !part.text.is_empty() {
                    writeln!(
                        out,
                        r"\renewcommand{{\{heading}}}{{{}}}",
                        escape(&part.text)?
                    )
                    .unwrap();
                }
                let mut itemsep = None;
                if matches!(part.family, "compact-references" | "named-references") {
                    let (gap, name) = part
                        .name
                        .split_once(' ')
                        .ok_or("missing bibliography label")?;
                    itemsep = Some(BibliographyGap::parse(gap)?);
                    if !name.is_empty() {
                        let label = index.label(name, "section", "")?;
                        writeln!(out, r"\phantomsection{label}").unwrap();
                        writeln!(
                            out,
                            r"\pdfbookmark[1]{{{}}}{{nav-{}}}",
                            super::text::heading(&part.text)?,
                            index.label_key(name)
                        )
                        .unwrap();
                    }
                    if part.family == "compact-references"
                        && page.is_some_and(|p| p.compact_bibliography())
                    {
                        out.push_str("\\compactreferences\n");
                    }
                }
                if part.family == "amsplain" {
                    writeln!(out, r"\bibliographystyle{{amsplain}}").unwrap();
                }
                let (alignment, sample) = if matches!(part.family, "bibliography" | "amsplain") {
                    let (opts, sample) = match part.name.split_once('\t') {
                        Some((_, s)) if s.is_empty() || s.contains('\t') => {
                            return Err("invalid bibliography sample".into());
                        }
                        Some(pair) => pair,
                        None => (part.name, widest.text.as_str()),
                    };
                    let alignment = if let Some((align, gap)) = opts.split_once(' ') {
                        itemsep = Some(BibliographyGap::parse(gap)?);
                        align
                    } else {
                        opts
                    };
                    (alignment, sample)
                } else {
                    ("auto", widest.text.as_str())
                };
                writeln!(out, r"\begin{{thebibliography}}{{{}}}", escape(sample)?).unwrap();
                if let Some(gap) = itemsep {
                    let amount = match gap {
                        BibliographyGap::Points(n) => format!("{n}pt"),
                        BibliographyGap::Lines(n) => format!(r"{n}\baselineskip"),
                    };
                    writeln!(out, r"\setlength{{\itemsep}}{{{amount}}}").unwrap();
                }
                if alignment != "auto" {
                    out.push_str(match alignment {
                        "left" => "\\raggedright\n",
                        "right" => "\\raggedleft\n",
                        "center" => "\\centering\n",
                        _ => return Err("invalid bibliography alignment".into()),
                    });
                }
                return Ok(true);
            }
            "references-end" => {
                self.active = false;
                out.push_str("\n\\end{thebibliography}\n\\endgroup\n");
                return Ok(true);
            }
            _ => (),
        }
        if self.active && entry(part) {
            return Err("invalid bibliography item".into());
        }
        if index.manual.is_empty() || !text(part, "[") {
            return Ok(false);
        }
        // bibitem emits the same three spans in every output mode.
        if self.active
            && let [item, close, tail @ ..] = *rest
            && entry(item)
            && text(close, "] ")
        {
            let label = item.text.trim();
            index.label(item.name, item.family, label)?;
            let option = if self.next.to_string() == label {
                self.next += 1;
                String::new()
            } else {
                let label = escape(label)?;
                if label.contains(']') {
                    format!("[{{{label}}}]")
                } else {
                    format!("[{label}]")
                }
            };
            writeln!(out, r"\bibitem{option}{{{}}}", id(item.name)).unwrap();
            *rest = tail;
            return Ok(true);
        }
        Ok(false)
    }

    /// Run in the inline writer, including theorem and proof titles and
    /// other nested text. Never turn a bare reference into a citation.
    pub(super) fn citation(
        part: &Span,
        rest: &mut &[Span],
        index: &mut Index,
    ) -> Result<Option<String>, String> {
        if index.manual.is_empty() || !text(part, "[") {
            return Ok(None);
        }
        // Only consume a complete, bracketed list of known keys. Keep
        // its optional locator (including inline math) on the live cite.
        let mut names = Vec::new();
        let mut cursor = *rest;
        while let [target, after, tail @ ..] = cursor {
            if target.kind != "ref"
                || target.family != "tex-bib"
                || !index.manual.contains(target.name)
            {
                break;
            }
            names.push(id(target.name));
            if text(after, "]") {
                *rest = tail;
                return Ok(Some(format!(r"\cite{{{}}}", names.join(","))));
            }
            if text(after, ", ") && tail.first().is_some_and(|s| s.kind == "ref") {
                cursor = tail;
                continue;
            }
            if after.kind == "text"
                && let Some(prefix) = after.text.strip_prefix(", ")
            {
                let count = tail
                    .iter()
                    .take_while(|s| matches!(s.kind, "text" | "inline" | "glue") && !text(s, "]"))
                    .count();
                if tail.get(count).is_some_and(|s| text(s, "]")) {
                    let mut note = escape(prefix)?;
                    note.push_str(&super::take_text(&mut &tail[..count], index)?);
                    if !note.is_empty() {
                        *rest = &tail[count + 1..];
                        return Ok(Some(format!(
                            r"\cite{}{{{}}}",
                            super::cite_option(note),
                            names.join(",")
                        )));
                    }
                }
            }
            break;
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::super::export;
    #[test]
    fn a_locator_inside_a_theorem_note_keeps_its_key_when_the_list_moves() {
        let body = concat!(
            "theorem-start 1 texsec-theorem\ndef\n|Definition\n",
            "theorem-info 1 definition\n\n|\nnote-start 1 \n\n|\n",
            "text 1 \n\n|[\nref 1 tex-bib\nbib-Book\n|\n",
            "text 1 \n\n|, Definition\u{a0}2.8\ntext 1 \n\n|]\nnote-end 1 \n\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|First interval.\ntheorem-end 1 \n\n|\n",
            "references-start 1 \n\n|References\nparagraph 1 \n\n|\n",
            "text 1 \n\n|[\ncaption 1 tex-bib\nbib-Book\n|11\ntext 1 \n\n|] \ntext 1 \n\n|Book.\n",
            "references-end 1 \n\n|\n"
        );
        for source in [body.to_owned(), body.replace("|11\n", "|4\n")] {
            let tex = export(&source).unwrap();
            assert!(
                tex.contains(r"\begin{definition}[{\cite[Definition~2.8]{Book}}]"),
                "{tex}"
            );
            assert!(!tex.contains(r"\hyperlink{cite."), "{tex}");
        }
    }

    #[test]
    fn the_class_numbers_and_links_an_ordered_list() {
        let input = concat!(
            "text 1 \n\n|[\nref 1 tex-bib\nbib-first\n|\ntext 1 \n\n|, \nref 1 tex-bib\nbib-other\n|\ntext 1 \n\n|]\n",
            "references-start 1 \n\n|References\nparagraph 1 \n\n|\n",
            "text 1 \n\n|[\ncaption 1 tex-bib\nbib-other\n|1\ntext 1 \n\n|] \ntext 1 \n\n|Other.\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|[\ncaption 1 tex-bib\nbib-first\n|A&B\ntext 1 \n\n|] \ntext 1 \n\n|First.\n",
            "references-end 1 \n\n|References\n"
        );
        let out = export(input).unwrap();
        assert!(out.contains(r"\cite{first,other}"), "{out}");
        let colored = format!(
            "article-ink 0 \n\n|255 0 0\ntext 1 \n\n|Read \n\
             inline-rule 0 rule\nemph\n|\narticle-ink 0 \n\n|255 0 0\ntext 1 \n\n|this\n\
             inline-rule 0 rule\nend\n|\narticle-ink 0 \n\n|255 0 0\ntext 1 \n\n| here \n\
             article-ink 0 \n\n|255 0 0\n{input}"
        );
        let colored = colored.replace(
            "\ntext 1 \n\n|, ",
            "\narticle-ink 0 \n\n|255 0 0\ntext 1 \n\n|, ",
        ).replacen(
            "\ntext 1 \n\n|]\n",
            "\narticle-ink 0 \n\n|255 0 0\ntext 1 \n\n|]\narticle-ink 0 \n\n|255 0 0\ntext 1 \n\n| once.\n",
            1,
        );
        let colored = export(&colored).unwrap();
        assert!(
            colored.contains(
                r"\textcolor[RGB]{255,0,0}{Read \emph{this} here \cite{first,other} once.}"
            ),
            "{colored}"
        );
        assert!(out.contains(r"\begin{thebibliography}{A\&B}"));
        assert!(out.contains(r"\bibitem{other}"));
        assert!(out.contains(r"\bibitem[A\&B]{first}"));
        let width = |option: &str| {
            let source = input.replacen(
                "references-start 1 \n\n|",
                &format!("references-start 1 bibliography\n{option}\n|"),
                1,
            );
            export(&source)
        };
        let numbered = width("auto\t99").unwrap();
        assert!(numbered.contains(r"\begin{thebibliography}{99}"));
        assert!(!numbered.contains(r"\bibliographystyle"));
        let dotted = export(&input.replacen(
            "references-start 1 \n\n|",
            "references-start 1 amsplain\nauto\t99\n|",
            1,
        ))
        .unwrap();
        assert!(dotted.contains("\\bibliographystyle{amsplain}\n\\begin{thebibliography}{99}"));
        assert!(dotted.contains(r"\cite{first,other}"));
        assert!(dotted.contains(r"\bibitem[A\&B]{first}"));
        assert!(
            width("right\tA&B")
                .unwrap()
                .contains("\\begin{thebibliography}{A\\&B}\n  \\raggedleft\n")
        );
        assert!(width("left -0.2lines\t99").unwrap().contains(
            "\\begin{thebibliography}{99}\n  \\setlength{\\itemsep}{-0.2\\baselineskip}\n  \\raggedright\n"
        ));
        assert!(
            width("auto 1.5")
                .unwrap()
                .contains(r"\setlength{\itemsep}{1.5pt}")
        );
        for bad in [
            "auto\t",
            "left\t9\t9",
            "invalid\t99",
            "auto NaNlines",
            "left 2linesmore",
            "left 1 2\t99",
        ] {
            assert!(width(bad).is_err(), "{bad}");
        }
        let located = input.replacen(
            "bib-other\n|\ntext 1 \n\n|]\n",
            "bib-other\n|\ntext 1 \n\n|, 補題[2]\ntext 1 \n\n|]\n",
            1,
        );
        let out = export(&located).unwrap();
        assert!(out.contains(r"\cite[{{補題[2]}}]{first,other}"), "{out}");
        for (align, command) in [
            ("left", r"\raggedright"),
            ("right", r"\raggedleft"),
            ("center", r"\centering"),
        ] {
            let aligned = input.replacen(
                "references-start 1 \n\n|",
                &format!("references-start 1 bibliography\n{align}\n|"),
                1,
            );
            let out = export(&aligned).unwrap();
            assert!(
                out.contains(&format!(
                    "\\begin{{thebibliography}}{{A\\&B}}\n  {command}\n"
                )),
                "{out}"
            );
            assert!(export(&aligned.replace(&format!("\n{align}\n"), "\nother\n")).is_err());
        }
        let listed = export(&input.replacen(
            "references-start 1 ",
            "list-start 1 \n\n|0 -\ntext 1 \n\n|Example\nreferences-start 1 ",
            1,
        ))
        .unwrap();
        assert!(
            listed.find(r"\end{itemize}").unwrap()
                < listed.find(r"\begin{thebibliography}").unwrap(),
            "{listed}"
        );
        assert!(!out.contains(r"\phantomsection"));
        assert!(export(input.split_once("references-end").unwrap().0).is_err());
        assert!(export(&input.replace("bib-first", "bib-other")).is_err());
    }
}
