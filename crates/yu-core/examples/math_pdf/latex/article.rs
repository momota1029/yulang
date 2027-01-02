//! Rebuild LaTeX page settings from checked, editable js-v1 spans.
mod blocks;
pub(super) mod headings;
pub(super) mod lists;
pub(super) mod minipage;
mod native;
pub(super) use native::size_command;
mod running;
mod spacing;
use super::Span;

/// An unnumbered chapter can have its own section and exercise series.
/// Keep the chapter counter untouched until the next real chapter.
pub(super) fn interlude(out: &mut String, label: &str) -> Result<(), String> {
    let label = label.trim();
    if label.is_empty() || !label.chars().all(char::is_alphanumeric) {
        return Err("invalid section series".into());
    }
    writeln!(
        out,
        r"
\begingroup
\setcounter{{section}}{{0}}
\renewcommand{{\thesection}}{{{label}.\arabic{{section}}}}
\renewcommand{{\theHsection}}{{interlude{label}.\arabic{{section}}}}
\ifcsname c@exercise\endcsname
  \setcounter{{exercise}}{{0}}
  \renewcommand{{\theexercise}}{{{label}.\arabic{{exercise}}}}
  \providecommand{{\theHexercise}}{{}}
  \renewcommand{{\theHexercise}}{{interlude{label}.\arabic{{exercise}}}}
\fi"
    )
    .unwrap();
    Ok(())
}
use std::{collections::BTreeMap, fmt::Write};
use yu_core::typeset::pdf::mixed::japanese::imported;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Class {
    Article,
    Report,
    Book,
}

impl Class {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Article => "article",
            Self::Report => "report",
            Self::Book => "book",
        }
    }

    pub(super) fn preamble(
        self,
        ja: bool,
        page: Option<&ArticlePage>,
        document_equations: bool,
    ) -> String {
        if self == Self::Article {
            let mut out = String::new();
            if !page.map_or(document_equations, |p| p.document_equations) {
                out.push_str("\\numberwithin{equation}{section}\n");
            }
            if !page.is_some_and(ArticlePage::standard_article) {
                out.push_str("\\counterwithin{figure}{section}\n\\counterwithin{table}{section}\n");
            }
            return out;
        }
        // book and report already give figures, tables and equations a
        // chapter counter. book has no abstract environment of its own.
        let mut out = if page.is_some_and(|p| p.open_left) {
            String::from("\\usepackage[even]{emptypage}\n")
        } else {
            String::from("\\usepackage{emptypage}\n")
        };
        if page.is_some_and(|p| p.section_equations) {
            out.push_str("\\numberwithin{equation}{section}\n");
        }
        if self == Self::Book {
            out.push_str(
                r"\providecommand{\abstractname}{Abstract}
\newenvironment{abstract}{\begin{quotation}\noindent\textbf{\abstractname}\par}{\end{quotation}}
",
            );
        }
        if ja && !page.is_some_and(|p| p.english) {
            out.push_str(
                r"\renewcommand{\bibname}{参考文献}
\renewcommand{\chaptername}{第}
\renewcommand{\appendixname}{付録}
\newcommand{\yuChapterNumber}{第{\thechapter}章}
\AddToHook{cmd/appendix/after}{\renewcommand{\yuChapterNumber}{付録{\thechapter}}}
",
            );
            if let Some(page) = page {
                page.chapters(&mut out);
            }
        }
        if self == Self::Book {
            // jsbook prints the folio in the outer corner on chapter
            // openings and a running title on the following pages.
            out.push_str(
                r"\makeatletter
\def\ps@plain{\let\@oddfoot\@empty\let\@evenfoot\@empty
  \def\@oddhead{\hfil\textbf{\thepage}}\def\@evenhead{\textbf{\thepage}\hfil}}
\makeatother
",
            );
            if ja && !page.is_some_and(|p| p.english) {
                out.push_str(
                    r"\renewcommand{\chaptermark}[1]{\markboth{\yuChapterNumber\quad #1}{}}
\renewcommand{\sectionmark}[1]{\markright{\thesection\quad #1}}
",
                );
            }
        }
        out
    }
}

// Keep the source counter family separate from the printed name.
// A lemma can share the counter of a theorem while another declaration
// with the same display name restarts its own sequence in every section.
#[derive(Default)]
pub(super) struct Statements(BTreeMap<(String, String), String>);

impl Statements {
    pub(super) fn needs_counter(&self) -> bool {
        self.0.keys().any(|(family, _)| family.is_empty())
    }

    pub(super) fn titles(&self) -> impl Iterator<Item = char> + '_ {
        self.0.keys().flat_map(|(_, title)| title.chars())
    }

    pub(super) fn environment(&mut self, part: &Span) -> &str {
        let family = match part.family.split_once('-') {
            Some(("texstar" | "texdoc" | "texsec" | "texchap", _)) => part.family,
            _ => "",
        };
        let next = self.0.len();
        self.0
            .entry((family.to_owned(), part.text.trim().to_owned()))
            .or_insert_with(|| format!("yuStatement{next}"))
    }

    // The first environment of a shared family owns the counter. Keep
    // its title empty for run-in steps, which supply their own caption.
    pub(super) fn step_counter(&mut self, part: &Span) -> &str {
        let next = self.0.len();
        self.0
            .entry((part.family.to_owned(), String::new()))
            .or_insert_with(|| format!("yuStep{next}"))
    }

    pub(super) fn declare(&self, out: &mut String, class: Class) -> Result<(), String> {
        let mut counters = BTreeMap::new();
        for ((family, title), env) in &self.0 {
            let name = super::escape(title)?;
            if family.is_empty() {
                writeln!(out, r"\newtheorem{{{env}}}[yuStatements]{{{name}}}").unwrap();
                continue;
            }
            // Migrated statements already contain the literal punctuation
            // and gap, and possibly a parenthesized title with a formula.
            if counters.is_empty() {
                out.push_str(
                    r"\newtheoremstyle{yuImported}{\topsep}{\topsep}{\itshape}{}{\bfseries}{}{0pt}{}
\theoremstyle{yuImported}
",
                );
            }
            let first = *counters.entry(family).or_insert(env);
            if family.starts_with("texstar-") {
                writeln!(out, r"\newtheorem*{{{env}}}{{{name}}}").unwrap();
            } else if first != env {
                writeln!(out, r"\newtheorem{{{env}}}[{first}]{{{name}}}").unwrap();
            } else {
                let scope = if family.starts_with("texsec-") {
                    "[section]"
                } else if class != Class::Article && family.starts_with("texchap-") {
                    "[chapter]"
                } else {
                    ""
                };
                writeln!(out, r"\newtheorem{{{env}}}{{{name}}}{scope}").unwrap();
            }
        }
        if !counters.is_empty() {
            out.push_str("\\theoremstyle{plain}\n");
        }
        Ok(())
    }
}

pub(super) fn heading(
    role: Option<&str>,
    span: &Span,
    page: Option<&ArticlePage>,
) -> Result<(&'static str, &'static str), String> {
    let (kind, star) = match role {
        Some("unit-short") => ("unit-short", "*"),
        Some(v) if v.starts_with("unit-short ") => ("unit-short", "*"),
        Some(v) => v.strip_suffix("-star").map_or((v, ""), |name| (name, "*")),
        None => ("", ""),
    };
    let chapter = (kind == "chapter" || span.family == "chapter")
        && page.is_some_and(|p| p.class != Class::Article);
    let name = if chapter {
        "chapter"
    } else {
        match kind {
            "part" => "part",
            "section" => "section",
            "subsection" => "subsection",
            "subsubsection" => "subsubsection",
            _ => match span.level {
                1 => "section",
                2 => "subsection",
                3 => "subsubsection",
                4 => "paragraph",
                5 => "subparagraph",
                n => return Err(format!("unsupported section depth {n}")),
            },
        }
    };
    Ok((name, star))
}

pub(super) fn gap(name: &str) -> Result<f32, String> {
    let n = name
        .strip_prefix("gap ")
        .and_then(|raw| raw.parse::<i32>().ok())
        .filter(|n| (-72000..=288000).contains(n))
        .ok_or("invalid vertical gap")?;
    Ok(n as f32 / 1000.)
}

pub(super) fn points_only(mut spans: &[Span<'_>]) -> bool {
    let mut found = false;
    while let Some((p, tail)) = spans.split_first() {
        match p.kind {
            "caption" if p.family == "texpoint" => found = true,
            "paragraph" | "display" => return found,
            "statement-end" if p.family == "layout" => {
                return found
                    && (p.name == "noindent"
                        || p.name.starts_with("pane ")
                        || p.name.starts_with("body ")
                        || p.name.starts_with("need-lines ")
                        || p.name.starts_with("enlarge-page "));
            }
            _ => return false,
        }
        spans = tail;
    }
    found
}

pub(super) fn layout_marker(
    name: &str,
    spans: &mut &[Span],
    page: Option<&ArticlePage>,
    preserve_gap: bool,
    out: &mut String,
    noindent: &mut bool,
) -> Result<bool, String> {
    // Explicit page controls also belong to amsart and ordinary articles.
    // Only class-specific spacing needs jsclasses metrics.
    match name {
        "next" => out.push_str("\n\\newpage\n"),
        "clear" => out.push_str("\n\\clearpage\n"),
        "noindent" => *noindent = true,
        "heading-break" => out.push_str("\\leavevmode\n"),
        _ if name.starts_with("enlarge-page ") => {
            let change = yu_core::typeset::pdf::mixed::book::PageAdjustment::parse(
                &name["enlarge-page ".len()..],
            )?;
            let star = if change.compact { "*" } else { "" };
            if change.lines != 0. {
                writeln!(
                    out,
                    "\n\\enlargethispage{star}{{{}\\baselineskip}}",
                    change.lines
                )
                .unwrap();
            }
            if change.points != 0. || change.lines == 0. {
                writeln!(out, "\n\\enlargethispage{star}{{{}pt}}", change.points).unwrap();
            }
        }
        "smallskip" | "medskip" | "bigskip" => writeln!(out, "\n\\par\\{name}").unwrap(),
        _ if name.starts_with("need-lines ") => {
            let (mode, n) = yu_core::typeset::pdf::mixed::japanese::imported::line_request(
                &name["need-lines ".len()..],
            )?;
            let cmd = match mode {
                "exact" => "Needspace",
                "fill" => "Needspace*",
                _ => "needspace",
            };
            writeln!(out, "\n\\{cmd}{{{n}\\baselineskip}}").unwrap();
        }
        "thispage plain" => out.push_str("\\thispagestyle{plain}\n"),
        "thispage empty" => out.push_str("\\thispagestyle{empty}\n"),
        _ => return class_marker(name, spans, page, preserve_gap, out, noindent),
    }
    Ok(true)
}

fn class_marker(
    name: &str,
    spans: &mut &[Span],
    page: Option<&ArticlePage>,
    preserve_gap: bool,
    out: &mut String,
    noindent: &mut bool,
) -> Result<bool, String> {
    let Some(page) = page else { return Ok(false) };
    match name {
        "begin-cover center" | "begin-cover left" => {
            // The class owns the initial page number and the transition
            // back to two columns. Do not create a second page.1 target.
            out.push_str("\n\\begin{titlepage}\n\\hypersetup{pageanchor=false}\n");
            if name == "begin-cover center" {
                out.push_str("\\centering\n");
            }
        }
        "end-cover" => out.push_str("\n\\end{titlepage}\n"),
        "vfill" => out.push_str("\n\\par\\vfill\n"),
        _ if name.starts_with("page-titles ") => {
            let (even, odd) = name["page-titles ".len()..]
                .split_once('\t')
                .ok_or("expected two running titles")?;
            let left = running::label(even).ok_or("invalid even page title")?;
            let right = running::label(odd).ok_or("invalid odd page title")?;
            writeln!(out, r"\markboth{{{left}}}{{{right}}}").unwrap();
        }
        _ if name.starts_with("odd-title ") => {
            let right =
                running::label(&name["odd-title ".len()..]).ok_or("invalid odd page title")?;
            writeln!(out, r"\markright{{{right}}}").unwrap();
        }
        "frontmatter" | "mainmatter" | "backmatter" if page.class == Class::Book => {
            writeln!(out, "\n\\{name}").unwrap();
        }
        "runin" if page.xe.is_none() => {
            if !page.columns {
                writeln!(out, "\n\\par\\addvspace{{{:.5}bp}}", 0.5 * page.cv).unwrap();
            }
            *noindent = true;
        }
        _ if name.starts_with("proof ") || name.starts_with("after-proof ") => {
            let skip = name
                .split_once(' ')
                .unwrap()
                .1
                .parse::<u32>()
                .ok()
                .filter(|&n| n <= 64000)
                .ok_or("invalid proof spacing")?;
            writeln!(out, "\n\\par\\addvspace{{{:.3}bp}}", skip as f32 / 1000.).unwrap();
            *noindent = name.starts_with("proof ");
        }
        "new-par" => out.push_str("\n\\par\n"),
        "qed-row" => out.push_str("\n\\par\\noindent "),
        _ if name.starts_with("qed-line ") => out.push_str(r"\hfill\ensuremath{\square}"),
        _ if name.starts_with("body ") => {
            let (size, gap) = name[5..]
                .split_once(' ')
                .ok_or("invalid body size and spacing")?;
            out.push_str("\n\\par");
            page.font(out, size)?;
            out.push('\n');
            page.set_parskip(out, gap, preserve_gap)?;
        }
        _ if name.starts_with("end-size ") => {
            let size = &name[9..];
            page.font(out, size)?;
            // A size chosen before \par also governs the next paragraph
            // when body_font immediately selects the same size.
            if let [next, tail @ ..] = *spans
                && next.kind == "statement-end"
                && next.family == "layout"
                && let Some((n, gap)) = next
                    .name
                    .strip_prefix("body ")
                    .and_then(|s| s.split_once(' '))
                && n == size
            {
                out.push_str("\\par\n");
                page.set_parskip(out, gap, preserve_gap)?;
                *spans = tail;
            } else {
                out.push(' ');
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

// The first size sets the ink. A different final size means the
// declaration was local to a group and its baseline skip was restored.
pub(super) fn subtitle_command(name: &str) -> Option<(&'static str, bool)> {
    let (size, line) = name.strip_prefix("subtitle ")?.split_once(' ')?;
    let size = size.parse::<u8>().ok()?;
    let line = line.parse::<u8>().ok()?;
    Some((size_command(size)?, size != line))
}

// The generic Yumark front matter supplies its own initial face. The
// Japanese page compositor replaces that face with the class design.
pub(super) fn front_size(name: &str) -> Result<Option<u8>, String> {
    let mut fields = name.split_ascii_whitespace();
    let default = match fields.next() {
        Some("title") => 17,
        Some("author" | "affiliation" | "date") => 12,
        _ => return Ok(None),
    };
    match fields.next() {
        None => Ok(Some(default)),
        Some(value) => value
            .parse::<u8>()
            .ok()
            .filter(|n| (5..=48).contains(n))
            .map(Some)
            .ok_or_else(|| "invalid front size".into()),
    }
}

#[derive(Clone, Copy)]
pub(super) struct Metrics {
    pub(super) native_mag: Option<f32>,
    ptex_article: bool,
    cjk: f64,
    em: f32,
    leading: f32,
    xe: Option<u8>,
}
impl Metrics {
    pub(super) fn jsclasses(self) -> bool {
        self.xe.is_none() && self.native_mag.is_none()
    }

    // Japanese JFM depth is .12zw, independent of the ink box of
    // the particular glyph selected by XeTeX.
    pub(super) fn js_depth(self) -> Option<f64> {
        self.jsclasses().then_some(0.12 * self.cjk)
    }

    pub(super) fn font(self, size: u8) -> (f32, f32) {
        let (width, pitch) = imported::dimensions(size, self.em, self.leading);
        let Some(design) = self.xe else {
            return (width, pitch);
        };
        (
            imported::article_design(design, u32::from(size)).unwrap_or(width),
            imported::article_pitch(design, size, self.leading).unwrap_or(pitch),
        )
    }
}

// The standard article has a centered A4 text grid. LaTeX's default 10pt
// article measure is considerably narrower and clips otherwise valid math.
pub(super) fn grid(fields: &str) -> Result<(u8, String), String> {
    let mut values = fields.split_ascii_whitespace();
    let mut next = |max| {
        values
            .next()
            .and_then(|s| s.parse::<u16>().ok())
            .filter(|n| (1..=max).contains(n))
            .ok_or("invalid article grid")
    };
    let width = next(595)?;
    let height = next(841)?;
    let leading = next(841)?;
    let size = next(255)?;
    // Older grid records ended at the design size.
    let mut paragraph = String::new();
    if let Some(indent) = values.next() {
        let indent = indent
            .parse::<u16>()
            .ok()
            .filter(|&n| n <= width)
            .ok_or("invalid article indent")?;
        let field = values.next().ok_or("missing article hyphen page setting")?;
        let penalty = yu_core::typeset::pdf::mixed::book::BreakPolicy::parse_broken_penalty(field)
            .ok_or("invalid article hyphen page setting")?;
        writeln!(paragraph, "\\setlength{{\\parindent}}{{{indent}bp}}").unwrap();
        // Older "true" meant leave the LaTeX article default in place.
        if field != "true" {
            writeln!(paragraph, "\\brokenpenalty={penalty}").unwrap();
        }
        if let Some(option) = values.next() {
            let field = option
                .strip_prefix("penalties=")
                .ok_or("invalid article grid")?;
            super::paragraph_penalties(
                &mut paragraph,
                super::ParagraphPenalties::parse(field)?,
                super::ParagraphPenalties::LATEX,
            );
            if let Some(option) = values.next() {
                let field = option
                    .strip_prefix("linecosts=")
                    .ok_or("invalid article grid")?;
                super::line_settings(&mut paragraph, super::LineSettings::parse(field)?);
            }
        }
    }
    if values.next().is_some() {
        return Err("invalid article grid".into());
    }
    let (design, pitch) = match size {
        11 => (11, 13.6),
        12 => (12, 14.5),
        _ => (10, 12.0),
    };
    let spread = f64::from(leading) * 72.27 / (72.0 * pitch);
    Ok((
        design,
        format!(
            "\\usepackage[centering,textwidth={width}bp,textheight={height}bp]{{geometry}}\n\\linespread{{{spread:.4}}}\n{paragraph}"
        ),
    ))
}

#[test]
fn article_grid_preserves_paragraph_defaults_and_validates_extensions() {
    let read = |tail: &str| grid(&format!("420 639 17 10{tail}")).map(|(_, text)| text);
    assert!(!read("").unwrap().contains("parindent"));
    assert!(
        read(" 0 false")
            .unwrap()
            .contains("\\setlength{\\parindent}{0bp}\n\\brokenpenalty=10000\n")
    );
    assert!(!read(" 20 true").unwrap().contains("brokenpenalty"));
    assert!(read(" 20 250").unwrap().contains(r"\brokenpenalty=250"));
    let changed = read(" 20 10000 penalties=0,-250,10000").unwrap();
    assert!(
        changed.contains("\\clubpenalty=0\n\\widowpenalty=-250\n\\displaywidowpenalty=10000\n")
    );
    assert!(read(" 20 10000 penalties=0,-250,10001").is_err());
    for invalid in [
        " 10",
        " 10 unknown",
        " -2 true",
        " 421 false",
        " 10 true more",
    ] {
        assert!(read(invalid).is_err());
    }
}

// Only bounded numbers are interpolated into the generated preamble.
pub(super) struct ArticlePage {
    native: Option<native::Native>,
    pub(super) stock: &'static str,
    pub(super) design: u8,
    pub(super) em: f32,
    pub(super) leading: f32,
    pub(super) geometry: String,
    pub(super) cjk: f64,
    pub(super) ipaex: bool,
    pub(super) class: Class,
    pub(super) options: String,
    cover: bool,
    open_left: bool,
    section_equations: bool,
    document_equations: bool,
    pub(super) english: bool,
    pub(super) emergency: Option<f64>,
    pub(super) article_font: Option<bool>,
    pub(super) ptex_article: bool,
    pub(super) microtype: yu_core::typeset::pdf::mixed::book::Microtype,
    xe: Option<u8>,
    parskip: Option<f32>,
    spread: f32,
    cv: f32,
    columns: bool,
    width: f32,
    skips: Option<[f32; 4]>,
    sub: (f64, f64),
    link_ink: Option<u32>,
}

impl ArticlePage {
    // A title contains nested font groups. Its outer font still controls
    // the tabular strut in the author row and the closing paragraph glue.
    // The two-column class uses the body pitch in that tabular.
    pub(super) fn maketitle(&self, out: &mut String) {
        if self.xe.is_some() || self.is_native() {
            out.push_str("\\maketitle\n");
            return;
        }
        let em = self.em;
        let cv = self.cv;
        let topsep = 0.5 * cv;
        let (title, title_pitch) = imported::dimensions(17, em, cv);
        let (author, pitch) = imported::dimensions(12, em, cv);
        let author_pitch = if self.columns { cv } else { pitch };
        writeln!(
            out,
            r"\begingroup
\linespread{{1}}\fontsize{{{em:.5}bp}}{{{cv:.5}bp}}\selectfont
\setlength{{\topsep}}{{{topsep:.5}bp}}\setlength{{\partopsep}}{{0pt}}
\renewcommand{{\LARGE}}{{\fontsize{{{title:.5}bp}}{{{title_pitch:.5}bp}}\selectfont}}
\renewcommand{{\large}}{{\fontsize{{{author:.5}bp}}{{{author_pitch:.5}bp}}\selectfont}}
\maketitle
\endgroup"
        )
        .unwrap();
    }

    pub(super) fn jsclasses(&self) -> bool {
        self.xe.is_none() && !self.is_native()
    }

    // Both article templates share the design size. Only ordinary
    // article specifies an OT1 or Latin Modern text family.
    pub(super) fn standard_article(&self) -> bool {
        self.xe.is_some() && !self.is_native()
    }

    pub(super) fn compact_trivlist(&self) -> bool {
        self.standard_article() && self.parskip.is_some_and(|n| n > 0.)
    }

    pub(super) fn xearticle(&self) -> bool {
        self.standard_article() && self.article_font.is_none()
    }

    pub(super) fn is_native(&self) -> bool {
        self.native.is_some()
    }

    pub(super) fn class_title(&self) -> bool {
        self.is_native() || self.xe.is_some()
    }

    // In two-column jsarticle the abstract in the full-width title box
    // is collected before maketitle. A one-column article may instead
    // have a separate abstract page preceding the title.
    pub(super) fn abstract_before_title(&self, before: bool, body: &str) -> bool {
        self.is_native() && (before || self.columns) && body.trim().is_empty()
    }

    pub(super) fn abstract_name(&self) -> &'static str {
        if self.english { "Abstract" } else { "概要" }
    }

    pub(super) fn unscaled(&self, n: f32) -> f32 {
        n / self.native.as_ref().map_or(1., |js| js.mag as f32)
    }

    pub(super) fn font_metrics(&self) -> Metrics {
        Metrics {
            native_mag: self.native.as_ref().map(|js| js.mag as f32),
            ptex_article: self.ptex_article,
            cjk: self.cjk,
            em: self.em,
            leading: self.leading,
            xe: self.xe,
        }
    }
    fn set_parskip(&self, out: &mut String, gap: &str, preserve_gap: bool) -> Result<(), String> {
        let gap = gap
            .parse::<u32>()
            .ok()
            .filter(|&n| n <= 144001)
            .ok_or("invalid paragraph spacing")?;
        // A minipage has a local zero parskip. A named size does not
        // reinstall the outer document's paragraph glue in that box.
        if preserve_gap && gap == 0 {
            return Ok(());
        }
        let skip = if gap == 0 {
            let Some(skip) = self.parskip else {
                writeln!(out, r"\setlength{{\parskip}}{{0pt plus 1pt}}").unwrap();
                return Ok(());
            };
            skip
        } else {
            self.unscaled((gap - 1) as f32 / 1000.)
        };
        writeln!(out, r"\setlength{{\parskip}}{{{skip:.5}bp}}").unwrap();
        Ok(())
    }
    pub(super) fn font(&self, out: &mut String, size: &str) -> Result<(), String> {
        let n = size
            .parse::<u8>()
            .ok()
            .filter(|n| (5..=48).contains(n))
            .ok_or("invalid body size")?;
        if self.is_native()
            && let Some(name) = size_command(n)
        {
            write!(out, r"\{name}").unwrap();
            return Ok(());
        }
        if self.skips.is_some() && self.jsclasses() {
            write!(
                out,
                r"\renewcommand{{\yuDisplayPitch}}{{{:.5}bp}}",
                self.display_pitch(n)
            )
            .unwrap();
            // jsclasses changes display glue in small and footnotesize.
            // A subsequent size declaration must restore the outer skips.
            match n {
                8 | 9 => {
                    let (skip, plus, minus) = if n == 8 {
                        (0.6, 0.2, 0.3)
                    } else {
                        (0.9, 0.3, 0.4)
                    };
                    write!(
                        out,
                        r"\yuCompactSkips{{{:.5}bp}}{{{:.5}bp}}{{{:.5}bp}}",
                        self.em * skip,
                        self.em * plus,
                        self.em * minus
                    )
                    .unwrap();
                }
                _ => out.push_str(r"\yuNormalSkips{}"),
            }
        }
        let (size, leading) = self.font_metrics().font(n);
        write!(
            out,
            r"\fontsize{{{size:.5}bp}}{{{:.5}bp}}\selectfont",
            leading / self.spread
        )
        .unwrap();
        Ok(())
    }
    pub(super) fn metrics(page: Option<&Self>) -> (f32, f32) {
        const PT: f32 = 72. / 72.27;
        page.map_or((10. * PT, 16. * PT), |p| (p.em, p.leading))
    }
    pub(super) fn from_span(span: &Span, index: &super::Index) -> Option<Self> {
        let mut paper = span.text.split_ascii_whitespace();
        let dimension = |raw: &str| {
            raw.parse::<f64>()
                .ok()
                .filter(|n| (0.0..=14400.0).contains(n))
        };
        let pw = dimension(paper.next()?)?;
        let ph = dimension(paper.next()?)?;
        let mut fields = BTreeMap::new();
        for part in span.name.strip_prefix("js-v1 ")?.split_ascii_whitespace() {
            let (name, value) = part.split_once('=')?;
            if name == "guides" {
                break;
            }
            if fields.insert(name, value).is_some() {
                return None;
            }
        }
        // A running footer may link to sections in a later chapter.
        let links;
        if let Some(names) = fields.get_mut("links")
            && !index.source_keys.is_empty()
        {
            links = names
                .split(',')
                .map(|name| index.source_name(name))
                .collect::<Vec<_>>()
                .join(",");
            *names = &links;
        }
        let length = |key| dimension(fields.get(key)?);
        let (width, height) = (length("width")?, length("height")?);
        let (left, top) = (length("left")?, length("top")?);
        let (em, leading) = (length("em")?, length("leading")?);
        let indent = length("indent")?;
        let cjk = length("zw")? / em;
        if width < 100.
            || height < 120.
            || left + width > pw + 0.02
            || top + height > ph + 0.02
            || !(3.0..=96.0).contains(&em)
            || !(0.6..=1.4).contains(&cjk)
            || !(0.6..=3.0).contains(&(leading / em))
            || indent > width
        {
            return None;
        }
        // Standard article.cls design sizes and baseline skips in TeX pt.
        let pt = em * 72.27 / 72.;
        let (design, skip) = if pt < 10.5 {
            (10, 12.)
        } else if pt < 11.5 {
            (11, 13.6)
        } else {
            (12, 14.5)
        };
        let spread = leading * 72.27 / (72. * skip);
        let article = fields.contains_key("article_font");
        let mm = 72. / 25.4;
        let same = |a: f64, b: f64| (a - b).abs() < 0.0001;
        // Identify only stock sizes article.cls itself can name. Custom
        // and rotated sheets keep their exact geometry below.
        let stock = if fields.contains_key("xe") {
            [
                ("letterpaper,", 612., 792.),
                ("legalpaper,", 612., 1008.),
                ("a4paper,", 210. * mm, 297. * mm),
                ("a5paper,", 148. * mm, 210. * mm),
                ("b5paper,", 176. * mm, 250. * mm),
            ]
            .into_iter()
            .find(|&(_, w, h)| same(pw, w) && same(ph, h))
            .map_or("", |(name, _, _)| name)
        } else {
            "a4paper,"
        };
        // A stock article can use the actual class lengths. In particular
        // its two side margins are rounded independently, not mirrored by
        // geometry. Older streams without the flag still use their lengths.
        let class_area = !stock.is_empty()
            && fields.contains_key("xe")
            && fields.get("class") == Some(&"article")
            && fields.get("geometry") == Some(&"false");
        let mut geometry = String::new();
        if !class_area {
            if article
                && !stock.is_empty()
                && same(left, top)
                && same(pw - width, 2. * left)
                && same(ph - height, 2. * top)
            {
                let margin = (left / mm * 1e6).round() / 1e6;
                writeln!(geometry, r"\usepackage[margin={margin}mm]{{geometry}}").unwrap();
            } else {
                writeln!(geometry,r"\usepackage[paperwidth={pw:.6}bp,paperheight={ph:.6}bp,left={left:.6}bp,top={top:.6}bp,textwidth={width:.6}bp,textheight={height:.6}bp]{{geometry}}").unwrap();
            }
        }
        if (!article && !class_area) || !same(spread, 1.) {
            writeln!(geometry, r"\linespread{{{spread:.6}}}").unwrap();
        }
        let tex_pt = 72. / 72.27;
        let set_indent = if class_area {
            fields.get("setindent") == Some(&"true")
        } else {
            !article
                || design == 12
                || !same(
                    indent,
                    if design == 11 {
                        17. * tex_pt
                    } else {
                        15. * tex_pt
                    },
                )
        };
        if set_indent {
            writeln!(geometry, r"\setlength{{\parindent}}{{{indent:.6}bp}}").unwrap();
        }
        // Keep old js-v1 documents readable when optional lengths are absent.
        // A zero footskip means the class printed the folio in the header.
        for (key, command) in [
            ("parskip", "parskip"),
            ("top_skip", "topskip"),
            ("footskip", "footskip"),
            ("jot", "jot"),
        ] {
            // Zero parskip deliberately removes article.cls's stretch
            // between paragraphs. Keeping it shifts every subsequent row
            // in two-column documents when TeX justifies the column.
            if let Some(size) = length(key).filter(|&v| (v > 0. || key == "parskip") && v < height)
            {
                let class_default = match key {
                    "top_skip" => f64::from(design),
                    "footskip" => 30.,
                    "jot" => 3.,
                    _ => -1.,
                };
                if (!article && !class_area) || !same(size, class_default * tex_pt) {
                    writeln!(geometry, r"\setlength{{\{command}}}{{{size:.6}bp}}").unwrap();
                }
            }
        }
        let class = match fields.get("class").copied() {
            Some("book") => Class::Book,
            Some("report") => Class::Report,
            Some("article") | None => Class::Article,
            _ => return None,
        };
        let mut options = String::new();
        let two_sided = fields.get("twoside").map_or_else(
            || length("even").is_some_and(|even| (left - even).abs() > 0.001),
            |&value| value == "true",
        );
        if class != Class::Article {
            options.push_str(if two_sided { ",twoside" } else { ",oneside" });
            options.push_str(if matches!(fields.get("open"), Some(&"1" | &"2")) {
                ",openright"
            } else {
                ",openany"
            });
            if fields.get("cover") == Some(&"false") {
                options.push_str(",notitlepage");
            }
        } else {
            if fields.get("cover") == Some(&"true") {
                options.push_str(",titlepage");
            }
            if two_sided {
                options.push_str(",twoside");
            }
        }
        let columns = fields.get("columns") == Some(&"2");
        if columns {
            options.push_str(",twocolumn");
            let gutter = length("gutter")?;
            let rule = length("columnrule")?;
            if gutter >= width || rule > gutter {
                return None;
            }
            if !class_area || !same(gutter, 10. * tex_pt) || rule != 0. {
                writeln!(geometry, r"\setlength{{\columnsep}}{{{gutter:.6}bp}}\setlength{{\columnseprule}}{{{rule:.6}bp}}").unwrap();
            }
        }
        let ptex_article = article
            && class == Class::Article
            && fields.contains_key("xe")
            && fields.get("article_japanese") == Some(&"ptex");
        if ptex_article {
            options.push_str(",dvipdfmx");
        }
        running::write(&mut geometry, &fields, leading)?;
        let native = native::Native::read(&fields, class, pw, ph);
        let mag = native.as_ref().map_or(1., |js| js.mag);
        Some(Self {
            native,
            stock,
            design,
            em: (em / mag) as f32,
            leading: (leading / mag) as f32,
            geometry,
            cjk,
            ipaex: fields.get("ipaex") == Some(&"true"),
            class,
            options,
            cover: fields
                .get("cover")
                .map_or(class != Class::Article, |v| *v == "true"),
            open_left: fields.get("open") == Some(&"2"),
            section_equations: fields.get("equations") == Some(&"section"),
            document_equations: fields.get("equations") == Some(&"document"),
            english: fields.get("english") == Some(&"true"),
            emergency: length("emergency"),
            ptex_article,
            article_font: match fields.get("article_font").copied() {
                Some("cm") => Some(false),
                Some("lmodern") => Some(true),
                _ => None,
            },
            microtype: yu_core::typeset::pdf::mixed::book::Microtype::parse(
                fields.get("microtype").copied(),
            )
            .ok()?,
            xe: fields
                .get("xe")
                .and_then(|s| s.parse().ok())
                .filter(|n| (10..=12).contains(n)),
            parskip: length("parskip")
                .filter(|&v| v < height)
                .map(|v| (v / mag) as f32)
                .or_else(|| (!article).then_some(0.)),
            spread: spread as f32,
            cv: (length("cv")
                .filter(|v| (0.6..=3.).contains(&(v / em)))
                .unwrap_or(leading)
                / mag) as f32,
            columns,
            width: (width / mag) as f32,
            sub: (
                length("sub_before").filter(|&n| n < height).unwrap_or(0.),
                length("sub_after").filter(|&n| n < height).unwrap_or(0.),
            ),
            link_ink: fields
                .get("blueink")
                .filter(|s| s.len() == 6 && s.bytes().all(|b| b.is_ascii_hexdigit()))
                .and_then(|s| u32::from_str_radix(s, 16).ok()),
            skips: {
                let skip = |key| length(key).filter(|&v| v <= 120.).map(|v| v as f32);
                (|| {
                    Some([
                        skip("above")?,
                        skip("below")?,
                        skip("above_short")?,
                        skip("below_short")?,
                    ])
                })()
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::export;

    const BOOK: &str = concat!(
        "paper 1 layout\njs-v1 class=book unit=10 em=10 zw=9.25 left=54 even=128 top=100 ",
        "width=400 height=620 leading=16 indent=9.25 open=1 cover=true equations=section\n|595 842\n",
    );

    #[test]
    fn standard_article_leaves_caption_names_spacing_and_counters_to_the_class() {
        let floats = concat!(
            "statement-end 1 layout\ngroup figure plain \n|\n",
            "paragraph 1 layout\ncaption\n|\nheading 1 texdoc-figure\nfig\n|Figure \n",
            "glue 1 layout\ncaption-gap\n|900 0 0\ntext 1 \n\n|First plot\n",
            "statement-end 1 layout\nendgroup\n|\n",
            "statement-end 1 layout\ngroup table centered t\n|\n",
            "paragraph 1 layout\ncaption\n|\nheading 1 texdoc-table\ntab\n|Table \n",
            "glue 1 layout\ncaption-gap\n|900 0 0\ntext 1 \n\n|Small sample\n",
            "statement-end 1 layout\nendgroup\n|\n",
        );
        for face in ["", " article_font=cm", " article_font=lmodern"] {
            let page = BOOK.replace(
                "class=book",
                &format!("class=article xe=10 english=true{face}"),
            );
            let tex = export(&format!("{page}{floats}")).unwrap();
            assert!(tex.contains(r"\caption{First plot}\label{fig}"), "{tex}");
            assert!(tex.contains(r"\caption{Small sample}\label{tab}"), "{tex}");
            for redundant in [
                "@makecaption",
                "figurename",
                "tablename",
                "counterwithin",
                "counterwithout",
                "usepackage{caption}",
            ] {
                assert!(!tex.contains(redundant), "{tex}");
            }
            let star = floats.replace("\ncaption\n", "\ncolon-caption\n");
            let tex = export(&format!("{page}{star}")).unwrap();
            assert!(tex.contains(r"\usepackage{caption}"), "{tex}");
            assert!(!tex.contains(r"\captionsetup{font=small"), "{tex}");
        }
    }

    #[test]
    fn standard_article_keeps_explicit_ptex_even_with_only_latin_text() {
        let page = BOOK.replace("class=book", "class=article xe=10 article_font=cm");
        let source = |page: &str, text: &str| {
            export(&format!("{page}paragraph 1 \n\n|\ntext 0 \n\n|{text}\n")).unwrap()
        };
        let old = source(&page, "日本語");
        assert!(old.starts_with("% !TeX program = xelatex\n"), "{old}");
        let page = page.replace("article_font=cm", "article_font=cm article_japanese=ptex");
        for text in ["日本語", "Café"] {
            let tex = source(&page, text);
            assert!(tex.starts_with("% !TeX program = uplatex\n"), "{tex}");
            assert!(tex.contains(",dvipdfmx]{article}"), "{tex}");
            assert!(tex.contains("\\usepackage[hidelinks]{hyperref}\n\\usepackage{pxjahyper}"));
            assert!(
                !tex.contains("xeCJK") && !tex.contains("fontspec") && !tex.contains("lmodern")
            );
        }
        let latin = source(
            &page.replace("article_font=cm", "article_font=lmodern"),
            "日本語",
        );
        assert!(latin.contains(r"\usepackage{lmodern}"));
    }

    #[test]
    fn xearticle_keeps_its_engine_when_the_last_japanese_word_is_removed() {
        let page = BOOK.replace("class=book", "class=article xe=10");
        let source = |page: &str, text: &str| {
            export(&format!("{page}paragraph 1 \n\n|\ntext 0 \n\n|{text}\n")).unwrap()
        };
        let latin = source(&page, "Café");
        assert!(latin.starts_with("% !TeX program = xelatex\n"), "{latin}");
        assert!(latin.contains(r"\usepackage{fontspec}"), "{latin}");
        for package in [
            "{lmodern}",
            "{fontenc}",
            "{inputenc}",
            "{xeCJK}",
            r"\yuHeadingFont",
        ] {
            assert!(!latin.contains(package), "{latin}");
        }
        let mixed = source(&page, "Café と珈琲");
        assert!(mixed.starts_with("% !TeX program = xelatex\n"));
        assert!(mixed.contains(r"\usepackage{xeCJK}"));
        for face in ["cm", "lmodern"] {
            let plain = source(
                &page.replace("xe=10", &format!("xe=10 article_font={face}")),
                "Café",
            );
            assert!(plain.starts_with("% !TeX program = pdflatex\n"), "{plain}");
            assert_eq!(plain.contains(r"\usepackage{lmodern}"), face == "lmodern");
            assert!(!plain.contains("fontspec"));
        }
    }

    #[test]
    fn headings_retain_extended_latin_letters_with_a_japanese_class() {
        let body = "paragraph 1 layout\nsection\n|\ndivision 1 section\ns\n|García と Łukasz\n";
        let tex = export(&format!("{BOOK}{body}")).unwrap();
        assert!(tex.contains(r"\section{García と Łukasz}"));
        assert!(tex.contains(r"\fontfamily{\sfdefault}"));
        assert!(!tex.contains("yuHeadSans"));
        let plain = export(&format!(
            "{BOOK}{}",
            body.replace("García と Łukasz", "導入")
        ))
        .unwrap();
        assert!(plain.contains("yuHeadSans"));
    }

    #[test]
    fn explicit_headers_replace_automatic_marks_and_leave_the_title_alone() {
        let spans = concat!(
            "paragraph 1 layout\nchapter-star\n|\nsection 1 chapter\npre\n|序章\n",
            "whole 1 \n\n|\nstatement-end 1 layout\npage-titles 左\t右\n|\n",
            "statement-end 1 layout\nodd-title A & B\n|\n",
            "statement-end 1 contents-entry\nchapter\n|付記\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|本文\n",
        );
        let source = format!("{BOOK}{spans}");
        let tex = export(&source).unwrap();
        assert!(tex.contains(r"\chapter*{序章}"));
        let body = tex.split_once(r"\begin{document}").unwrap().1;
        assert_eq!(body.matches(r"\markboth{").count(), 1, "{body}");
        assert!(tex.contains(r"\markboth{左}{右}"));
        assert!(tex.contains(r"\markright{A \& B}"));
        assert!(tex.contains(r"\phantomsection\addcontentsline{toc}{chapter}{付記}"));
        assert!(export(&source.replace("左\t右", "右")).is_err());
        assert!(export(&source.replace("\nchapter\n|付記", "\nunknown\n|付記")).is_err());
    }

    #[test]
    fn title_leaf_and_line_reservations_keep_their_document_structure() {
        let body = concat!(
            "statement-end 1 layout\nbegin-cover center\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Cover\n",
            "statement-end 1 layout\nend-cover\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|First\n",
            "statement-end 1 layout\nneed-lines auto 4\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Second\n",
            "statement-end 1 layout\nneed-lines exact 5\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Third\n",
            "statement-end 1 layout\nneed-lines fill 2\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Fourth\n"
        );
        let tex = export(&format!("{BOOK}{body}")).unwrap();
        let mut rest = tex.as_str();
        for word in [
            r"\usepackage{needspace}",
            r"\begin{titlepage}",
            r"\centering",
            "Cover",
            r"\end{titlepage}",
            "First",
            r"\needspace{4\baselineskip}",
            "Second",
            r"\Needspace{5\baselineskip}",
            "Third",
            r"\Needspace*{2\baselineskip}",
            "Fourth",
        ] {
            rest = rest
                .split_once(word)
                .unwrap_or_else(|| panic!("missing {word} in {tex}"))
                .1;
        }
        assert!(!tex.contains(r"\setcounter{page}"));
    }

    #[test]
    fn page_controls_survive_without_jsclasses_metrics() {
        let body = concat!(
            "amsart 0 \n\n|11 letter 0 document left\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|First\n",
            "statement-end 1 layout\nnext\n|\n",
            "statement-end 1 layout\nthispage empty\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Second\n",
            "statement-end 1 layout\nneed-lines auto 3\n|\n",
            "statement-end 1 layout\nclear\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Third\n"
        );
        let out = export(body).unwrap();
        let mut tail = out.as_str();
        for word in [
            "{amsart}",
            "First",
            r"\newpage",
            r"\thispagestyle{empty}",
            "Second",
            r"\needspace{3\baselineskip}",
            r"\clearpage",
            "Third",
        ] {
            tail = tail
                .split_once(word)
                .unwrap_or_else(|| panic!("missing {word} in {out}"))
                .1;
        }
    }

    #[test]
    fn parts_and_initial_frontmatter_do_not_become_sections_or_authors() {
        let body = concat!(
            "statement-end 1 layout\nfrontmatter\n|\n",
            "paragraph 1 layout\ntitle\n|front\ntext 1 \n\n|基礎\n",
            "paragraph 1 layout\ndate\n|front\ntext 1 \n\n|研究会\n",
            "statement-end 1 layout\ngap 2000\n|\n",
            "paragraph 1 layout\ndate\n|front\ntext 1 \n\n|三月\n",
            "statement-end 1 layout\nmainmatter\n|\n",
            "paragraph 1 layout\npart\n|\ndivision 1 part\nseries\n|準備\n",
            "paragraph 1 layout\nchapter\n|\ndivision 1 chapter\nc\n|記法\n",
            "paragraph 1 layout\npart-star\n|\nsection 1 part\n\n|補足\n",
        );
        let tex = export(&format!("{BOOK}{body}")).unwrap();
        let mut rest = tex.as_str();
        for item in [
            r"\frontmatter",
            r"\author{}",
            r"\date{研究会\\[2.0000bp]三月}",
            r"\maketitle",
            r"\mainmatter",
            r"\part{準備}\label{series}",
            r"\chapter{記法}\label{c}",
            r"\part*{補足}",
        ] {
            rest = rest
                .split_once(item)
                .unwrap_or_else(|| panic!("{item}: {tex}"))
                .1;
        }
    }

    #[test]
    fn chapters_preserve_title_date_and_distinct_kinds_of_breaks() {
        let body = concat!(
            "paragraph 1 layout\ntitle\n|front\narticle-size 0 \n\n|19\ntext 1 \n\n|幾何学\n",
            "statement-end 1 layout\ngap 2000\n|\n",
            "paragraph 1 layout\nsubtitle\n|front\ntext 1 \n\n|演習\n",
            "paragraph 1 layout\naffiliation\n|front\ntext 1 \n\n|春\n",
            "statement-end 1 layout\nfrontmatter\n|\n",
            "paragraph 1 layout\nchapter-star\n|\nsection 1 section\npref\n|序\n",
            "statement-end 1 layout\nnext\n|\nstatement-end 1 layout\nclear\n|\n",
            "statement-end 1 layout\nmainmatter\n|\n",
            "paragraph 1 layout\nchapter\n|\ndivision 1 chapter\nmain\n|本章\n",
            "paragraph 1 layout\nsection\n|\ndivision 1 section\ns\n|準備\n",
            "statement-end 1 layout\nbackmatter\n|\n",
        );
        let tex = export(&format!("{BOOK}{body}")).unwrap();
        assert!(
            tex.split_once(r"\maketitle")
                .unwrap()
                .1
                .contains(r"\frontmatter")
        );
        for item in [
            r"\documentclass[a4paper,10pt,twoside,openright]{book}",
            r"\numberwithin{equation}{section}",
            r"\fontsize{17.28000bp}",
            r"\\[2.0000bp]{演習}",
            r"\date{春}",
            r"\frontmatter",
            r"\chapter*{序}\label{pref}",
            r"\newpage",
            r"\clearpage",
            r"\mainmatter",
            r"\chapter{本章}\label{main}",
            r"\section{準備}\label{s}",
            r"\backmatter",
        ] {
            assert!(tex.contains(item), "{item}: {tex}");
        }
        let left = export(&BOOK.replace("open=1", "open=2")).unwrap();
        assert!(left.contains(r"\usepackage[even]{emptypage}"));
        let article = export(&format!(
            "{}statement-end 1 tex-appendix\nja\n|\n",
            BOOK.replace("class=book", "class=article")
        ))
        .unwrap();
        assert!(article.contains(r"\renewcommand{\thesection}{付録\Alph{section}}"));
    }

    #[test]
    fn title_uses_the_class_strut_and_rigid_paragraph_glue() {
        let paper = BOOK.replace("class=book", "class=article cv=16 parskip=0");
        let title = "paragraph 1 layout\ntitle\n|front\ntext 1 \n\n|Test\n";
        let single = export(&format!("{paper}{title}")).unwrap();
        let double = export(&format!(
            "{}{title}",
            paper.replace("cv=16", "cv=16 columns=2 gutter=10 columnrule=0")
        ))
        .unwrap();
        for tex in [&single, &double] {
            let (preamble, _) = tex.split_once(r"\usepackage[hidelinks]{hyperref}").unwrap();
            assert!(preamble.contains(r"\patchcmd{\maketitle}{\vskip 60\p@}{\vskip 60.00000bp}"));
            assert!(!preamble.contains(r"\CJKfamily"));
            assert!(tex.contains(r"\setlength{\parskip}{0.000000bp}"));
            assert!(tex.contains(r"\setlength{\topsep}{8.00000bp}"));
            assert!(tex.contains("\\maketitle\n\\endgroup"));
        }
        let inline = export(&format!(
            "{}{title}",
            paper.replace("cover=true", "cover=false")
        ))
        .unwrap();
        assert!(!inline.contains(r"\patchcmd{\maketitle}"));
        assert!(single.contains(r"\renewcommand{\large}{\fontsize{12.00000bp}{17.00000bp}"));
        assert!(double.contains(r"\renewcommand{\large}{\fontsize{12.00000bp}{16.00000bp}"));
    }

    #[test]
    fn imported_counter_families_share_numbers_by_identity_instead_of_the_printed_name() {
        let mut input = BOOK.to_owned();
        for (family, name) in [
            ("texchap-main", "Claim"),
            ("texchap-main", "Lemma"),
            ("texsec-local", "Claim"),
            ("texstar-x", "Note"),
            ("texdoc-a", "Fact"),
        ] {
            input.push_str(&format!("paragraph 1 layout\nstatement\n|\nheading 1 {family}\n\n|{name}\ntext 1 \n\n|.\nstatement-end 1 layout\nafter-statement\n|\n"));
        }
        let tex = export(&input).unwrap();
        for item in [
            r"\newtheorem{yuStatement0}{Claim}[chapter]",
            r"\newtheorem{yuStatement1}[yuStatement0]{Lemma}",
            r"\newtheorem{yuStatement2}{Claim}[section]",
            r"\newtheorem*{yuStatement3}{Note}",
            r"\newtheorem{yuStatement4}{Fact}",
        ] {
            assert!(tex.contains(item), "{item}: {tex}");
        }
        let edited = export(&input.replace("texchap-main", r"texchap-\input{x}")).unwrap();
        assert!(!edited.contains(r"\input"));
    }

    #[test]
    fn description_labels_use_the_class_specific_japanese_width() {
        let head = BOOK.replace(
            "zw=9.25",
            "zw=9.247 cv=16 size=10 engine=js mag=fixed stock=a4 sheetscale=1 parskip=5",
        );
        let body = concat!(
            "statement-end 1 list\ndescription 1 0 0 false\n|\n",
            "list-start 1 sequence\ndescription\n|0 -\nterm-start 1 \n\n|\n",
            "text 1 \n\n|Title\nterm-end 1 \n\n|\ntext 1 \n\n|Details.\n",
            "statement-end 1 list\nend\n|\n",
        );
        for class in ["article", "report", "book"] {
            let input = head.replace("class=book", &format!("class={class}")) + body;
            for (engine, unit) in [("js", "zw"), ("lua", r"\zw")] {
                let tex = export(&input.replace("engine=js", &format!("engine={engine}"))).unwrap();
                let expected = format!(r"\setlist[description,1]{{labelsep=1{unit}}}");
                assert_eq!(tex.matches(&expected).count(), 1, "{tex}");
                assert!(tex.contains(r"\begin{description}"), "{tex}");
            }
        }
    }

    #[test]
    fn jsclasses_drop_unused_tikz_and_keep_colour_support() {
        let js = BOOK.replace(
            "zw=9.25",
            "zw=9.247 cv=16 size=10 engine=js mag=fixed stock=a4 sheetscale=1 parskip=5",
        );
        let plain = export(&format!("{js}paragraph 1 \n\n|\ntext 1 \n\n|Plain\n")).unwrap();
        assert!(plain.contains(r"\usepackage{graphicx,booktabs}"), "{plain}");
        let coloured = export(&format!(
            "{js}paragraph 1 \n\n|\narticle-ink 0 \n\n|0 0 128\ntext 1 \n\n|Blue\n"
        ))
        .unwrap();
        assert!(
            coloured.contains(r"\textcolor") && coloured.contains(",tikz,"),
            "{coloured}"
        );
        let tag = js.replace("engine=js", "engine=js tag=sans blueink=145AC8");
        let tag = export(&format!("{tag}paragraph 1 \n\n|\ntext 1 \n\n|Plain\n")).unwrap();
        assert!(
            tag.contains(r"\color[HTML]") && tag.contains(",tikz,"),
            "{tag}"
        );
    }

    #[test]
    fn articles_keep_ams_boldsymbol_unless_a_formula_uses_bm() {
        let js = BOOK.replace("class=book", "class=article").replace(
            "zw=9.25",
            "zw=9.247 cv=16 size=10 engine=js mag=fixed stock=a4 sheetscale=1 parskip=5",
        );
        for head in [js.as_str(), "", "amsart 0 \n\n|10 letter 0 document left\n"] {
            let body = format!("{head}paragraph 1 \n\n|\ninline 1 \n\n|<mi>𝜶</mi>\n");
            let plain = export(&format!(
                "{body}inline 1 \n\n|<mrow><mi>x</mi><mo lspace='0.277778em' rspace='0.277778em'>mod</mo><mi>n</mi></mrow>\n"
            )).unwrap();
            assert!(plain.contains(r"\bmod"), "{plain}");
            assert!(plain.contains(r"\boldsymbol{\alpha}"), "{plain}");
            assert!(!plain.contains(",bm}"), "{plain}");

            let marked = export(&format!(
                "{body}inline 1 \n\n|<mpadded data-yu='2500 0 0 0 255 246 198 1'><mi>x</mi></mpadded>\n"
            ))
            .unwrap();
            assert!(marked.contains(r"\bm{x}"), "{marked}");
            assert_eq!(marked.matches(",bm}").count(), 1, "{marked}");
        }
    }

    #[test]
    fn uptex_embeds_japanese_faces_without_replacing_the_latin_family() {
        let head = BOOK.replace(
            "zw=9.25",
            "zw=9.247 cv=16 size=10 engine=js mag=fixed stock=a4 sheetscale=1 parskip=5",
        );
        let package = r"\usepackage[haranoaji,noalphabet]{pxchfon}";
        for class in ["article", "report", "book"] {
            let input = head.replace("class=book", &format!("class={class}"));
            let tex = export(&input).unwrap();
            assert!(tex.starts_with("% !TeX program = uplatex\n"), "{tex}");
            assert_eq!(tex.matches(package).count(), 1);
            assert!(tex.contains(r"\usepackage{pxjahyper}"));
            let lua = export(&input.replace("engine=js", "engine=lua")).unwrap();
            assert!(lua.starts_with("% !TeX program = lualatex\n"), "{lua}");
            assert!(!lua.contains("pxchfon") && !lua.contains("pxjahyper"));
        }
    }

    #[test]
    fn named_size_changes_preserve_document_spacing_until_an_explicit_override() {
        let head = BOOK.replace(
            "zw=9.25",
            "zw=9.247 cv=16 size=10 engine=lua mag=fixed stock=a4 sheetscale=1 parskip=5",
        );
        let body = concat!(
            "statement-end 1 layout\nbody 9 0\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|First\n",
            "statement-end 1 layout\nbody 10 0\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Next\n",
        );
        let ordinary = export(&format!("{head}{body}")).unwrap();
        let (_, text) = ordinary.split_once(r"\begin{document}").unwrap();
        assert!(
            text.contains(r"\small")
                && text.contains(r"\normalsize")
                && !text.contains(r"\parskip"),
            "{ordinary}"
        );
        let changed = export(&format!(
            "{head}{}",
            body.replace("body 9 0", "body 9 2501")
        ))
        .unwrap();
        let (_, text) = changed.split_once(r"\begin{document}").unwrap();
        assert!(
            text.contains(r"\setlength{\parskip}{2.50000bp}")
                && text.contains(r"\setlength{\parskip}{5.00000bp}"),
            "{changed}"
        );
    }

    #[test]
    fn sizes_and_paragraph_gaps_are_bounded_and_do_not_leak_into_the_next_word() {
        let body = concat!(
            "statement-end 1 layout\nbody 12 2501\n|\n",
            "paragraph 1 \n\n|\narticle-size 0 \n\n|8\ntext 1 \n\n|small\ntext 1 \n\n| normal\n",
            "statement-end 1 layout\nend-size 10\n|\n",
        );
        let tex = export(&format!("{BOOK}{body}")).unwrap();
        assert!(tex.contains(r"\fontsize{12.00000bp}"));
        assert!(tex.contains(r"\setlength{\parskip}{2.50000bp}"));
        assert!(tex.contains(r"\fontsize{8.00000bp}{11.00000bp}\selectfont small} normal"));
        for bad in [
            "body 49 1",
            "body 6 144002",
            r"body 9\input 1",
            "body 8 -1",
            "end-size 0",
            "gap 288001",
            "need-lines auto 0",
            "need-lines exact 1025",
            r"need-lines \input 12",
        ] {
            assert!(export(&format!("{BOOK}{}", body.replace("body 12 2501", bad))).is_err());
        }
    }
}
