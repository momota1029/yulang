//! Semantic markup from the evaluated manuscript, before pagination.
//! User strings enter through text escaping, label encoding, or checked
//! math and panel readers. Never execute a TeX engine here.
mod beamer;
mod display;
mod math;
mod panels;
mod text;
use self::text::{escape, key};
use super::scene::language;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    sync::Arc,
};
use yu_core::typeset::pdf::mixed::English;
type Tex = Result<String, String>;

pub(super) fn export(input: &str) -> Tex {
    let spans = parse(input)?;
    let mut paper = Paper::default();
    if spans.iter().any(|s| s.kind == "slide-start") {
        let (layout, body) = match spans.as_slice() {
            [head, rest @ ..] if head.kind == "slide-format" => {
                (beamer::Layout::read(&head.text)?, rest)
            }
            rest => (beamer::Layout::SLIDES, rest),
        };
        beamer::assemble(&mut paper, body, layout)?;
        paper.finish(Some(layout))
    } else {
        paper.assemble(&spans)?;
        paper.finish(None)
    }
}

struct Span<'a> {
    kind: &'a str,
    slide_size: Option<u16>,
    family: &'a str,
    level: usize,
    name: &'a str,
    text: String,
    english: Option<Arc<English>>,
}
fn parse(input: &str) -> Result<Vec<Span<'_>>, String> {
    let mut lines = input.lines().peekable();
    let mut result = vec![];
    let mut languages = language::Languages::default();
    let mut slide_size = None;
    while let Some(line) = lines.next() {
        let mut fields = line.splitn(3, ' ');
        let kind = fields.next().unwrap();
        let level = fields
            .next()
            .and_then(|n| n.parse().ok())
            .ok_or("missing span level")?;
        let family = fields.next().ok_or("missing span family")?;
        let name = lines.next().ok_or("missing span name")?;
        let mut text = lines
            .next()
            .and_then(|x| x.strip_prefix('|'))
            .ok_or("missing span text")?
            .to_owned();
        while let Some(more) = lines.next_if(|x| x.starts_with('|')) {
            text.push('\n');
            text.push_str(&more[1..]);
        }
        if kind == "slide-size" {
            slide_size = Some(text.parse().map_err(|_| "invalid slide text size")?);
        } else if kind == "language-start" {
            languages.push(&text)?;
        } else if kind == "language-end" {
            languages.pop()?;
        } else if !matches!(kind, "keep" | "enter" | "leave" | "paper" | "columns") {
            result.push(Span {
                kind,
                slide_size: slide_size.take(),
                level,
                family,
                name,
                text,
                english: languages.current().cloned(),
            });
        }
    }
    languages.finish()?;
    Ok(result)
}

#[derive(Default)]
struct Index {
    labels: BTreeMap<String, (String, String)>,
    references: Vec<(String, String)>,
    books: BTreeMap<String, String>,
    citations: Vec<String>,
    cited: BTreeSet<String>,
}
impl Index {
    fn label(&mut self, name: &str, family: &str, title: &str) -> Tex {
        if name.is_empty() {
            return Ok(String::new());
        }
        if self
            .labels
            .insert(name.into(), (family.into(), title.trim().into()))
            .is_some()
        {
            return Err(format!("duplicate label {name:?}"));
        }
        Ok(format!(r"\label{{{}}}", key(name)))
    }
    fn reference(&mut self, s: &Span) -> Tex {
        let (name, family) = if s.kind == "auto-ref" {
            (s.text.as_str(), "")
        } else {
            (s.name, s.family)
        };
        if name.is_empty() {
            return Err("empty reference".into());
        }
        let i = self.references.len();
        self.references.push((name.into(), family.into()));
        let id = key(name);
        Ok(match (s.kind, family) {
            ("page", _) => format!(r"\pageref{{{id}}}"),
            ("prefix-ref", "equation") => format!(r"{}\eqref{{{id}}}", escape(&s.text)?),
            (_, "equation") => format!(r"\eqref{{{id}}}"),
            _ => format!("\0{i}\0"),
        })
    }
    fn bibliography(&self) -> Tex {
        let mut out = String::new();
        if !self.citations.is_empty() {
            writeln!(
                out,
                "\n\\begin{{thebibliography}}{{{}}}",
                self.citations.len()
            )
            .unwrap();
            for k in &self.citations {
                let text = self
                    .books
                    .get(k)
                    .ok_or_else(|| format!("unknown bibliography key {k:?}"))?;
                writeln!(out, "\\bibitem{{{}}} {}", key(k), escape(text)?).unwrap()
            }
            out.push_str("\\end{thebibliography}\n");
        }
        Ok(out)
    }
    fn resolve(&self, source: &str, ja: bool) -> Tex {
        let refs = self
            .references
            .iter()
            .map(|(name, want)| {
                let (family, title) = self
                    .labels
                    .get(name)
                    .ok_or_else(|| format!("unknown label {name:?}"))?;
                if !want.is_empty() && family != want {
                    return Err(format!("expected {want} for {name:?}, got {family}"));
                }
                let prefix = match (family.as_str(), ja) {
                    ("equation", false) => "",
                    ("equation", true) => "式",
                    ("section", false) => "Section",
                    ("chapter", false) => "Chapter",
                    ("section" | "chapter", true) => "第",
                    ("figure", false) => "Figure",
                    ("figure", true) => "図",
                    ("table", false) => "Table",
                    ("table", true) => "表",
                    _ => title.as_str(),
                };
                let suffix = match (family.as_str(), ja) {
                    ("section", true) => "節",
                    ("chapter", true) => "章",
                    _ => "",
                };
                let cmd = if family == "equation" { "eqref" } else { "ref" };
                let gap = if prefix.ends_with(|c: char| c.is_ascii_alphanumeric()) {
                    "~"
                } else {
                    ""
                };
                Ok(format!(
                    "{}{gap}\\{cmd}{{{}}}{suffix}",
                    escape(prefix)?,
                    key(name)
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        // NUL never occurs in escaped input. Resolve forward references
        // once, after all names have been registered.
        let mut out = String::new();
        for (i, part) in source.split('\0').enumerate() {
            if i % 2 == 0 {
                out.push_str(part)
            } else {
                out.push_str(
                    part.parse::<usize>()
                        .ok()
                        .and_then(|j| refs.get(j))
                        .ok_or("invalid reference")?,
                )
            }
        }
        Ok(out)
    }
}

fn inline(s: &Span, index: &mut Index) -> Result<Option<String>, String> {
    let data = &s.text;
    Ok(Some(match s.kind {
        "text" => language::encode(data, s.english.as_deref(), escape, r"\-", |word, keep| {
            if keep {
                format!(r"\mbox{{{word}}}")
            } else {
                word
            }
        })?,
        "inline" => format!("$ {} $", math::formula(data)?),
        "glue" => {
            let mut x = data.split_whitespace();
            let natural = x
                .next()
                .and_then(|n| n.parse::<u32>().ok())
                .ok_or("invalid glue")?;
            let fill = if x.next() == Some("*") {
                r"\hfill{}"
            } else {
                ""
            };
            format!("\\hspace{{{}em}}{fill}", f64::from(natural) / 1000.)
        }
        "bottom" => {
            let note = data.splitn(3, ' ').nth(2).ok_or("invalid footnote")?;
            format!(r"\footnote{{{}}}", escape(note)?)
        }
        "auto-ref" | "page" | "ref" | "prefix-ref" => index.reference(s)?,
        "citation" => {
            if index.cited.insert(data.clone()) {
                index.citations.push(data.clone())
            }
            format!(r"\cite{{{}}}", key(data))
        }
        "defer" => return Err("defer needs page layout and cannot be exported to LaTeX".into()),
        _ => return Ok(None),
    }))
}
fn take_text(spans: &mut &[Span], index: &mut Index) -> Tex {
    let mut out = String::new();
    while let Some((first, tail)) = spans.split_first() {
        let Some(part) = inline(first, index)? else {
            break;
        };
        out.push_str(&part);
        *spans = tail;
    }
    Ok(out)
}

fn close_lists(lists: &mut Vec<&str>, depth: usize, body: &mut String) {
    while lists.len() > depth {
        writeln!(body, "\\end{{{}}}", lists.pop().unwrap()).unwrap()
    }
}
#[derive(Default)]
struct Paper {
    index: Index,
    title: String,
    authors: Vec<String>,
    front: String,
    body: String,
    statements: BTreeMap<String, String>,
    catalogue: bool,
}
impl Paper {
    fn assemble(&mut self, mut spans: &[Span]) -> Result<(), String> {
        let mut opened = Vec::new();
        let mut wide = false;
        let mut lists = Vec::new();
        let Self {
            index,
            title,
            authors,
            front,
            body,
            statements,
            catalogue,
        } = self;
        while let Some((part, tail)) = spans.split_first() {
            spans = tail;
            let data = &part.text;
            let kind = part.kind;
            if !matches!(kind, "list-start" | "list-item") {
                close_lists(&mut lists, 0, body)
            }
            match kind {
                "paragraph" if data == "front" => {
                    let text = take_text(&mut spans, index)?;
                    match part.family {
                        "title" if title.is_empty() => *title = text,
                        "author" => authors.push(text),
                        "affiliation" => {
                            writeln!(front, "\\begin{{center}}{text}\\end{{center}}").unwrap()
                        }
                        "abstract" => {
                            writeln!(front, "\\begin{{abstract}}\n{text}\n\\end{{abstract}}")
                                .unwrap()
                        }
                        _ => writeln!(front, "{text}\\par").unwrap(),
                    }
                }
                "paragraph" => body.push_str("\n\n"),
                "section" | "division" => {
                    let label = index.label(part.name, part.family, "")?;
                    let cmd = match part.level {
                        1 => "section",
                        2 => "subsection",
                        3 => "subsubsection",
                        4 => "paragraph",
                        5 => "subparagraph",
                        n => return Err(format!("unsupported section depth {n}")),
                    };
                    writeln!(body, "\\{cmd}{{{}}}{label}", escape(data)?).unwrap();
                }
                "heading" => {
                    let label = index.label(part.name, part.family, data)?;
                    let next = statements.len();
                    let env = statements
                        .entry(data.trim().to_string())
                        .or_insert_with(|| format!("yuStatement{next}"));
                    opened.push(env.clone());
                    let text = take_text(&mut spans, index)?;
                    write!(body, "\\begin{{{env}}}{label}\n{}", text.trim_start()).unwrap();
                }
                "statement-end" => {
                    let env = opened.pop().ok_or("unmatched end of statement")?;
                    writeln!(body, "\n\\end{{{env}}}").unwrap();
                }
                "outline" | "auto-outline" => body.push_str("\n\\tableofcontents\n"),
                "list-start" | "list-item" => {
                    let (depth, n) = data.split_once(' ').ok_or("invalid list item")?;
                    let depth = depth.parse::<usize>().map_err(|_| "invalid list depth")?;
                    if depth > lists.len() || depth >= 4 {
                        return Err("unsupported list depth".into());
                    }
                    let env = if n == "-" { "itemize" } else { "enumerate" };
                    // Only the first outer item carries list-start. Nested lists
                    // and changes of marker open an environment at their own depth.
                    if lists.is_empty() && kind != "list-start" {
                        return Err("unmatched list item".into());
                    }
                    if kind == "list-start" || lists.get(depth) != Some(&env) {
                        close_lists(&mut lists, depth, body);
                        writeln!(body, "\n\\begin{{{env}}}").unwrap();
                        if n != "-" {
                            let start = n.parse::<i32>().map_err(|_| "invalid list start")?;
                            let counter = ["enumi", "enumii", "enumiii", "enumiv"]
                                [lists.iter().filter(|x| **x == "enumerate").count()];
                            writeln!(
                                body,
                                "\\setcounter{{{counter}}}{{{}}}",
                                i64::from(start) - 1
                            )
                            .unwrap();
                        }
                        lists.push(env);
                    } else {
                        close_lists(&mut lists, depth + 1, body);
                    }
                    writeln!(body, "\\item {}", take_text(&mut spans, index)?).unwrap();
                }
                "wide-start" if !wide => wide = true,
                "wide-end" if wide => wide = false,
                "whole" => (),
                "drawing" | "grid" | "sketch" => {
                    let panel = panels::render(kind, data)?;
                    if let [p, c, rest @ ..] = spans
                        && p.kind == "paragraph"
                        && c.kind == "numbered-caption"
                    {
                        spans = rest;
                        let env = match c.family {
                            "figure" => "figure",
                            "table" => "table",
                            _ => return Err("unknown float kind".into()),
                        };
                        let star = if wide { "*" } else { "" };
                        let text = take_text(&mut spans, index)?;
                        let label = index.label(c.name, env, &c.text)?;
                        writeln!(body,"\n\\begin{{{env}{star}}}[htbp]\n\\centering\n{panel}\n\\caption{{{}}}{label}\n\\end{{{env}{star}}}",text.trim()).unwrap();
                    } else {
                        writeln!(body, "\n\\begin{{center}}\n{panel}\n\\end{{center}}").unwrap()
                    }
                }
                "display" => writeln!(body, "\n{}", display::render(data, index)?).unwrap(),
                "catalogue" if !*catalogue => {
                    *catalogue = true;
                    body.push_str("\n\\YumarkBibliography{}\n");
                }
                "work" if *catalogue => {
                    let mut fields = data.splitn(3, '\t');
                    let name = fields.next().unwrap();
                    let text = fields.nth(1).ok_or("invalid bibliography record")?;
                    if index.books.insert(name.into(), text.into()).is_some() {
                        return Err(format!("duplicate bibliography key {name}"));
                    }
                }
                _ => body.push_str(
                    &inline(part, index)?
                        .ok_or_else(|| format!("unsupported manuscript element {kind}"))?,
                ),
            }
        }
        if !opened.is_empty() {
            return Err("missing end of statement".into());
        }
        if wide {
            return Err("missing end of wide panel".into());
        }
        close_lists(&mut lists, 0, body);
        Ok(())
    }

    fn finish(self, slides: Option<beamer::Layout>) -> Tex {
        if !self.catalogue && !self.index.citations.is_empty() {
            return Err("citation without bibliography".into());
        }
        let body = self
            .body
            .replace(r"\YumarkBibliography{}", &self.index.bibliography()?);
        let mut document = String::new();
        if !self.title.is_empty() || !self.authors.is_empty() {
            writeln!(
                document,
                "\\title{{{}}}\n\\author{{{}}}\n\\date{{}}\n\\maketitle",
                self.title,
                self.authors.join(" \\and ")
            )
            .unwrap();
        }
        document.push_str(&self.front);
        document.push_str(&body);
        let ja=document.chars().chain(self.statements.keys().flat_map(|s|s.chars())).any(|c|
            matches!(c,'\u{3000}'..='\u{30ff}'|'\u{3400}'..='\u{9fff}'|'\u{ff00}'..='\u{ffef}'));
        let fonts = if ja {
            r"\usepackage{xeCJK}
\setCJKmainfont[BoldFont=HaranoAjiGothic-Medium.otf]{HaranoAjiMincho-Regular.otf}
\renewcommand{\abstractname}{概要}
\renewcommand{\contentsname}{目次}
\renewcommand{\figurename}{図}
\renewcommand{\tablename}{表}
\renewcommand{\refname}{参考文献}"
        } else {
            r"\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}"
        };
        let engine = if ja { "xelatex" } else { "pdflatex" };
        let mut out = if let Some(layout) = slides {
            beamer::preamble(ja, engine, layout)
        } else {
            format!(
                r"% !TeX program = {engine}
\documentclass[a4paper,10pt]{{article}}
{fonts}
\usepackage{{amsmath,amsthm,amssymb,mathtools,bm}}
\usepackage{{graphicx,tikz,booktabs}}
\usepackage[hidelinks]{{hyperref}}
\numberwithin{{equation}}{{section}}
\counterwithin{{figure}}{{section}}
\counterwithin{{table}}{{section}}
\newcounter{{yuStatements}}[section]
\renewcommand{{\theyuStatements}}{{\thesection.\arabic{{yuStatements}}}}
\setcounter{{secnumdepth}}{{5}}
\emergencystretch=2em
"
            )
        };
        for (name, env) in &self.statements {
            writeln!(
                out,
                "\\newtheorem{{{env}}}[yuStatements]{{{}}}",
                escape(name)?
            )
            .unwrap();
        }
        if document.contains("\\mathscr{") {
            out.push_str("\\usepackage{mathrsfs}\n");
        }
        out.push_str("\\begin{document}\n");
        out.push_str(&self.index.resolve(&document, ja)?);
        out.push_str("\n\\end{document}\n");
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordinary_text_cannot_emit_control_sequences_or_labels() {
        let out =
            export("paragraph 1 \n\n|\ntext 1 \n\n|a & b\n|\\input{secret} 5% ^ ~ # _\n").unwrap();
        assert!(!out.contains(r"\input{secret}"));
        assert!(out.contains(r"a \& b \textbackslash{}input\{secret\} 5\%"));
        assert!(!key("a}b").contains('}'));
        assert_ne!(key("a}b"), key(&key("a}b")));
        assert!(escape("a\0b").is_err());
    }

    #[test]
    fn language_overrides_do_not_leak_across_paragraph_groups() {
        let out = export(concat!(
            "language-start 1 \n\n|en\tYu-Mark\texample\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|YuMark & example \\input{example}\n",
            "language-end 1 \n\n|\nparagraph 1 \n\n|\ntext 1 \n\n|YuMark example\n",
        ))
        .unwrap();
        assert!(out.contains(r"Yu\-Mark \& \mbox{example} \textbackslash{}input\{example\}"));
        assert!(out.contains("\n\nYuMark example\n"));
        assert!(
            export("language-start 1 \n\n|en\tfoo}\\input{bar\nlanguage-end 1 \n\n|\n").is_err()
        );
    }

    #[test]
    fn nested_lists_follow_item_depth_and_marker_kind() {
        let out = export(concat!(
            "list-start 1 \n\n|0 9\ntext 1 \n\n|Outer\n",
            "list-item 1 \n\n|1 -\ntext 1 \n\n|Inner\n",
            "list-item 1 \n\n|2 -\ntext 1 \n\n|Child\n",
            "list-item 1 \n\n|1 -\ntext 1 \n\n|Next\n",
            "list-item 1 \n\n|1 3\ntext 1 \n\n|Third\n",
            "list-item 1 \n\n|0 10\ntext 1 \n\n|Last\n",
        ))
        .unwrap();
        assert_eq!(out.matches("\\begin{itemize}").count(), 2);
        assert_eq!(out.matches("\\begin{enumerate}").count(), 2);
        assert!(out.contains("\\setcounter{enumi}{8}"));
        assert!(out.contains("\\setcounter{enumii}{2}"));
        assert!(out.contains("\\end{itemize}\n\\item Next"));
        assert!(out.contains("\\end{enumerate}\n\\item Last"));
        assert!(export("list-item 1 \n\n|0 -\n").is_err());
        assert!(export("list-start 1 \n\n|0 -\nlist-item 1 \n\n|2 -\n").is_err());
    }

    #[test]
    fn citations_follow_first_use_without_needing_bibtex() {
        let out = export(concat!(
            "citation 1 \n\n|y\ncitation 1 \n\n|x\ncitation 1 \n\n|y\n",
            "catalogue 1 \n\n|\nwork 1 \n\n|x\t[1]\tOne\nwork 1 \n\n|y\t[2]\tTwo\n"
        ))
        .unwrap();
        assert_eq!(out.matches("\\bibitem").count(), 2);
        assert!(out.find("\\bibitem{y}").unwrap() < out.find("\\bibitem{x}").unwrap());
        assert!(export("citation 1 \n\n|x\ncatalogue 1 \n\n|\n").is_err());
    }

    #[test]
    fn labels_resolve_forward_and_validate_family() {
        let intro = "auto-ref 1 \n\n|a\n";
        let s = "division 1 section\na\n|方法\n";
        let out = export(&format!("{intro}{s}")).unwrap();
        assert!(out.contains("第\\ref{a}節"));
        assert!(out.contains("program = xelatex"));
        assert!(export(intro).is_err());
        assert!(export(&s.repeat(2)).is_err());
        assert!(export(&format!("ref 1 equation\na\n|\n{s}")).is_err());
        assert!(export("defer 1 \n0\n|8\n").is_err());
    }
}
