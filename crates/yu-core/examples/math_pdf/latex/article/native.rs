//! Recover jsclasses choices while the editor still has the authored
//! document class. Only known options and checked lengths enter the preamble.
use super::{ArticlePage, Class, running};
use std::{collections::BTreeMap, fmt::Write};

const PT: f64 = 72.0 / 72.27;
const MM: f64 = 72.0 / 25.4;

#[derive(Debug)]
pub(super) struct Native {
    pub(super) mag: f64,
    pub(super) zw_unit: &'static str,
    drawing_unit: f64,
    // Only the pTeX classes select an eight-bit text encoding.
    modern: Option<bool>,
    preamble: String,
    lecture: Option<Lecture>,
}

#[derive(Debug)]
struct Lecture {
    large: bool,
    color: String,
    before: f64,
    after: f64,
    alone: f64,
    headings: BTreeMap<&'static str, (&'static str, u8, bool)>,
    rules: BTreeMap<&'static str, String>,
    has_mark: bool,
    running: bool,
}

pub(super) fn decimal(n: f64) -> String {
    format!("{n:.5}")
        .trim_end_matches('0')
        .trim_end_matches('.')
        .to_owned()
}

pub(in super::super) fn size_command(size: u8) -> Option<&'static str> {
    Some(match size {
        6 => "tiny",
        7 => "scriptsize",
        8 => "footnotesize",
        9 => "small",
        10 => "normalsize",
        12 => "large",
        14 => "Large",
        17 => "LARGE",
        20 => "huge",
        22 => "Huge",
        _ => return None,
    })
}

impl Native {
    pub(super) fn read(f: &BTreeMap<&str, &str>, class: Class, pw: f64, ph: f64) -> Option<Self> {
        let value = |key| f.get(key).copied();
        let flag = |key| value(key) == Some("true");
        let length = |key| {
            value(key)?
                .parse::<f64>()
                .ok()
                .filter(|n| (0.0..=14400.).contains(n))
        };
        let (engine, prefix) = match value("engine")? {
            "js" => ("uplatex", "js"),
            "lua" => ("lualatex", "ltjs"),
            _ => return None,
        };
        let up = engine == "uplatex";
        let size = value("size")?.parse::<u8>().ok()?;
        if !matches!(size, 8..=12 | 14 | 17 | 20 | 21 | 25 | 30 | 36 | 43) {
            return None;
        }
        let stock = value("stock")?;
        let class_stock = value("class_stock").unwrap_or(stock);
        let valid = |name: &str| {
            matches!(
                name,
                "a3" | "a4" | "a5" | "a6" | "b4" | "b5" | "b6" | "letter" | "legal"
            )
        };
        if !valid(class_stock) || !(valid(stock) || matches!(stock, "iso-b4" | "iso-b5" | "iso-b6"))
        {
            return None;
        }
        let em = length("em")?;
        let zw = length("zw")?;
        let cv = length("cv")?;
        let leading = length("leading")?;
        let spread = leading / cv;
        if !(0.1..=6.).contains(&spread) || (zw / em - 0.9247).abs() > 0.0001 {
            return None;
        }
        let mut options = String::new();
        if up {
            options.push_str("uplatex,dvipdfmx,");
        }
        let mag = match (up, value("mag")?) {
            (true, "mag") => em / (10. * PT),
            (true, "nomag") => {
                options.push_str("nomag,");
                1.
            }
            (true, "fixed") => {
                options.push_str("nomag*,");
                1.
            }
            (false, "fixed") => 1.,
            _ => return None,
        };
        let scaled = length("sheetscale")?;
        let true_paper = (scaled - 1.).abs() < 1e-5;
        if !(0.8..=4.31).contains(&mag) || (!true_paper && (scaled - mag).abs() > 1e-5) {
            return None;
        }
        write!(options, "{size}pt,{class_stock}paper").unwrap();
        if flag("landscape") {
            options.push_str(",landscape");
        }
        if flag("english") {
            options.push_str(",english");
        }
        if value("columns") == Some("2") {
            options.push_str(",twocolumn");
        }
        if flag("twoside") != (class == Class::Book) {
            options.push_str(if flag("twoside") {
                ",twoside"
            } else {
                ",oneside"
            });
        }
        if flag("cover") != (class != Class::Article) {
            options.push_str(if flag("cover") {
                ",titlepage"
            } else {
                ",notitlepage"
            });
        }
        if class != Class::Article {
            options.push_str(match value("open") {
                Some("2") => ",openleft",
                Some("1") if class == Class::Report => ",openright",
                Some("0") if class == Class::Book => ",openany",
                _ => "",
            });
        }
        // jsclasses can issue a special before dividing the paper by \mag.
        // Keep it by default. Imported jsarticle sources can instead leave
        // the paper to the driver, with hyperref's original option defaults.
        let class_paper = up
            && true_paper
            && !flag("geometry")
            && (mag - 1.).abs() > 1e-5
            && !(class == Class::Article && value("papersize") == Some("false"));
        if class_paper {
            options.push_str(",papersize");
        }
        let mut preamble = format!(
            "% !TeX program = {engine}\n\\documentclass[{options}]{{{prefix}{}}}\n",
            class.name(),
        );
        let mm = |n: f64| decimal(n / (MM * mag));
        let pt = |n: f64| decimal(n / (PT * mag));
        let mut heads = String::new();
        running::headers(&mut heads, f, leading, Some(mag))?;
        let mut geometry = Vec::new();
        if flag("geometry") {
            if true_paper && (mag - 1.).abs() > 1e-5 {
                geometry.push("truedimen".to_string());
            }
            // Preserve the class grid if geometry selects another stock.
            // jsclasses b5paper is JIS, geometry b5paper is ISO.
            match stock {
                "b4" | "b5" | "b6" => geometry.push(format!("{stock}j")),
                _ if stock.strip_prefix("iso-").unwrap_or(stock) != class_stock => geometry.push(
                    format!("{}paper", stock.strip_prefix("iso-").unwrap_or(stock)),
                ),
                _ => {}
            }
            let left = length("left")?;
            let top = length("top")?;
            let right = (pw - left - length("width")?).max(0.);
            let bottom = (ph - top - length("height")?).max(0.);
            if mm(left) == mm(right) && mm(top) == mm(bottom) && mm(left) == mm(top) {
                geometry.push(format!("margin={}mm", mm(left)));
            } else {
                for (edge, n) in [
                    ("left", left),
                    ("right", right),
                    ("top", top),
                    ("bottom", bottom),
                ] {
                    geometry.push(format!("{edge}={}mm", mm(n)));
                }
            }
            if flag("setfooter") {
                geometry.push(format!("footskip={}mm", mm(length("footskip")?)));
            }
            if flag("setheader") && heads.is_empty() {
                geometry.push(format!("headsep={}mm", mm(length("headsep")?)));
            }
        } else {
            // A running head does not imply a geometry layout. Loading
            // geometry here would reset the class grid and parse jsclasses'
            // bare papersize option as a key missing its value.
            for (name, explicit) in [
                ("headheight", f.contains_key("headheight")),
                ("headsep", flag("setheader")),
                ("footskip", flag("setfooter")),
            ] {
                if explicit {
                    writeln!(
                        preamble,
                        r"\setlength{{\{name}}}{{{}pt}}",
                        pt(length(name)?)
                    )
                    .unwrap();
                }
            }
        }
        if !geometry.is_empty() {
            writeln!(preamble, r"\usepackage[{}]{{geometry}}", geometry.join(",")).unwrap();
        }
        preamble.push_str(&heads);
        if heads.is_empty() && value("numbering") == Some("none") {
            preamble.push_str("\\pagestyle{empty}\n");
        }
        if (spread - 1.).abs() > 1e-5 {
            writeln!(preamble, r"\linespread{{{}}}", decimal(spread)).unwrap();
        }
        preamble.push_str("\\usepackage{amsmath,amssymb,amsthm,mathtools,bm}\n");
        for (key, default) in [
            ("parskip", 0.),
            ("indent", zw),
            ("jot", 3. * PT * mag),
            ("gutter", 2. * zw),
            ("columnrule", 0.),
        ] {
            if let Some(n) = length(key).filter(|n| (n - default).abs() > 1e-4) {
                let cmd = match key {
                    "indent" => "parindent",
                    "gutter" => "columnsep",
                    "columnrule" => "columnseprule",
                    _ => key,
                };
                writeln!(preamble, r"\setlength{{\{cmd}}}{{{}pt}}", pt(n)).unwrap();
            }
        }
        let mut flex = String::new();
        for (keyword, key) in [("plus", "display_plus"), ("minus", "display_minus")] {
            if let Some(n) = length(key).filter(|n| *n > 0. && *n <= 288.) {
                write!(flex, " {keyword} {}pt", pt(n)).unwrap();
            }
        }
        for (key, cmd, default) in [
            ("above", "abovedisplayskip", 1.1 * em),
            ("below", "belowdisplayskip", 0.9 * em),
            ("above_short", "abovedisplayshortskip", 0.),
            ("below_short", "belowdisplayshortskip", 0.9 * em),
        ] {
            let elastic = matches!(key, "above" | "below") && value("display_plus").is_some();
            let extra = if elastic { flex.as_str() } else { "" };
            if let Some(n) = length(key).filter(|n| elastic || (n - default).abs() > 1e-4) {
                writeln!(
                    preamble,
                    r"\AtBeginDocument{{\setlength{{\{cmd}}}{{{}pt{extra}}}}}",
                    pt(n)
                )
                .unwrap();
            }
        }
        let lecture = if flag("custom") {
            let color = value("ink")
                .filter(|s| s.len() == 6 && s.bytes().all(|c| c.is_ascii_hexdigit()))
                .unwrap_or("000000")
                .to_uppercase();
            let skip = |key| length(key).filter(|&v| v <= 200.).unwrap_or(0.) / mag;
            Some(Lecture {
                large: length("title")? / zw > 1.6,
                color,
                before: skip("rule_before"),
                after: skip("rule_after"),
                alone: skip("rule_only"),
                headings: BTreeMap::new(),
                rules: BTreeMap::new(),
                has_mark: false,
                running: !heads.is_empty(),
            })
        } else {
            None
        };
        preamble.push_str("\\usepackage{graphicx,tikz,booktabs}\n");
        if up {
            // Match the Japanese faces of the native preview. A system
            // dvipdfmx map may only reference unembedded printer fonts.
            // Keep the Latin family and mathematical alphabets independent.
            preamble.push_str("\\usepackage[haranoaji,noalphabet]{pxchfon}\n");
        }
        if value("tag") == Some("sans") {
            let ink = value("blueink")
                .filter(|s| s.len() == 6 && s.bytes().all(|c| c.is_ascii_hexdigit()))
                .map_or_else(String::new, |rgb| format!(r"\color[HTML]{{{rgb}}}"));
            // Use mathtools' public tag form so that both the counter and
            // references stay live when the author inserts an equation.
            writeln!(
                preamble,
                r"\newtagform{{lecture}}{{{ink}\small\sffamily(}}{{)}}
\usetagform{{lecture}}"
            )
            .unwrap();
        }
        if class_paper {
            preamble.push_str("\\usepackage[hidelinks,setpagesize=false]{hyperref}\n");
        } else {
            preamble.push_str("\\usepackage[hidelinks]{hyperref}\n");
        }
        if up {
            preamble.push_str("\\usepackage{pxjahyper}\n");
        }
        if let Some(field) = value("broken") {
            let penalty =
                yu_core::typeset::pdf::mixed::book::BreakPolicy::parse_broken_penalty(field)?;
            writeln!(preamble, "\\brokenpenalty={penalty}").unwrap();
        }
        if let Some(field) = value("penalties") {
            use super::super::ParagraphPenalties;
            super::super::paragraph_penalties(
                &mut preamble,
                ParagraphPenalties::parse(field).ok()?,
                ParagraphPenalties::LATEX,
            );
        }
        if let Some(field) = value("linecosts") {
            super::super::line_settings(
                &mut preamble,
                super::super::LineSettings::parse(field).ok()?,
            );
        }
        // A forced extra pass can make upLaTeX choose an overlong line
        // next to inline math. Keep jsclasses' normal setting unless the
        // author opted into an allowance.
        if let Some(em) = length("emergency") {
            writeln!(
                preamble,
                r"\setlength{{\emergencystretch}}{{{}em}}",
                decimal(em)
            )
            .unwrap();
        } else if !up {
            // LuaTeX-ja can have very little stretchable space around
            // inline code in an otherwise Japanese paragraph.
            preamble.push_str("\\emergencystretch=3em\n");
        }
        if class == Class::Article && value("equations") != Some("document")
            || value("equations") == Some("section")
        {
            preamble.push_str("\\numberwithin{equation}{section}\n");
        }
        if class == Class::Article && lecture.is_none() {
            preamble
                .push_str("\\counterwithin{figure}{section}\n\\counterwithin{table}{section}\n");
        }
        if flag("xurl") {
            preamble.push_str("\\usepackage{xurl}\n");
        }
        Some(Self {
            mag,
            zw_unit: if up { "zw" } else { r"\zw" },
            modern: up.then(|| flag("modern")),
            drawing_unit: length("unit").filter(|n| (1.0..=96.).contains(n))? / mag,
            preamble,
            lecture,
        })
    }
}

impl ArticlePage {
    pub(in super::super) fn compact_bibliography(&self) -> bool {
        self.class == Class::Article && self.native.as_ref().is_some_and(|n| n.lecture.is_some())
    }
    // The panel stream gives drawing coordinates in thousandths of
    // the manuscript's design unit. jsclasses can select a different
    // text em and may also magnify the DVI as a whole.
    pub(in super::super) fn drawing_unit(&self) -> Option<f64> {
        Some(self.native.as_ref()?.drawing_unit)
    }

    pub(in super::super) fn lesson_heading(
        &mut self,
        role: Option<&str>,
        command: &'static str,
        hidden_number: bool,
    ) -> Option<(&'static str, String, bool)> {
        let lecture = self.native.as_mut()?.lecture.as_mut()?;
        let (role, mark) = role?.split_once(' ').unwrap_or((role?, ""));
        if !matches!(role, "unit" | "unit-short" | "unit-first") {
            return None;
        }
        let (name, level) = match command {
            "section" if hidden_number => ("lessonhead", 1),
            "subsection" if hidden_number => ("sublessonhead", 2),
            "subsubsection" if hidden_number => ("subsublessonhead", 3),
            "section" if role == "unit-first" => ("firsthead", 1),
            "section" => ("parthead", 1),
            "subsection" => ("subparthead", 2),
            "subsubsection" => ("subsubparthead", 3),
            _ => return None,
        };
        lecture
            .headings
            .insert(name, (command, level, hidden_number));
        let mark = if !mark.is_empty() && matches!(role, "unit" | "unit-short") {
            lecture.has_mark = true;
            format!("\\markboth{{{}}}{{}}\n", running::label(mark)?)
        } else {
            String::new()
        };
        Some((name, mark, role == "unit"))
    }

    pub(in super::super) fn lecture_rule(
        &mut self,
        data: &str,
        after_heading: bool,
    ) -> Option<String> {
        let native = self.native.as_mut()?;
        let lecture = native.lecture.as_mut()?;
        let before = if after_heading {
            lecture.before
        } else {
            lecture.alone
        };
        let rule = super::super::panels::horizontal_rule(data, native.mag as f32, Some(self.width))
            .ok()?;
        let code = format!(
            "\\par\\vspace{{{}bp}}{}\\vspace{{{}bp}}",
            decimal(before),
            rule.trim().strip_prefix(r"\par")?,
            decimal(lecture.after)
        );
        let name = if after_heading && lecture.before != lecture.alone {
            "headruleline"
        } else {
            "breakline"
        };
        if lecture.rules.entry(name).or_insert_with(|| code.clone()) == &code {
            Some(format!("\\{name}\n"))
        } else {
            Some(format!("{code}\n"))
        }
    }

    pub(in super::super) fn native_preamble(
        &self,
        document: &str,
        text: impl Iterator<Item = char>,
        typewriter_underscore: bool,
    ) -> Option<String> {
        let native = self.native.as_ref()?;
        let mut out = native.preamble.clone();
        if let Some(lmodern) = native.modern {
            let fonts = super::super::structured::fonts::TextFonts {
                lmodern,
                amsart: false,
            };
            let preamble = fonts.preamble(text, typewriter_underscore);
            if !preamble.is_empty() {
                writeln!(out, "{preamble}").unwrap();
            }
        }
        if let Some(lecture) = &native.lecture {
            let size = if lecture.large { "LARGE" } else { "Large" };
            // Only replace the heading of this local bibliography. In
            // particular, ordinary \section and subsequent lists keep
            // their class definitions and the running mark is untouched.
            if document.contains(r"\compactreferences") {
                writeln!(
                    out,
                    r"\usepackage{{etoolbox}}
\makeatletter
\newcommand{{\compactreferences}}{{%
  \patchcmd{{\thebibliography}}{{\section*{{\refname}}}}{{%
    \par\addvspace{{1.55ex plus .6ex}}\noindent
    {{\sffamily\bfseries\gtfamily\color[HTML]{{{}}}\refname}}\par\nobreak\vspace{{.2ex}}}}{{}}{{}}%
  \let\@mkboth\@gobbletwo}}
\makeatother",
                    lecture.color
                )
                .unwrap();
            }
            // Keep section numbers, bookmarks and running marks live without
            // changing the class's own \section in the same manuscript.
            if !lecture.headings.is_empty() {
                out.push_str("\\makeatletter\n");
                for (&name, &(cmd, level, hidden_number)) in &lecture.headings {
                    let face = if name == "firsthead" {
                        ""
                    } else {
                        r"\sffamily"
                    };
                    if hidden_number {
                        // The author's heading is unprinted only as to
                        // its number. The label still names a section.
                        writeln!(
                            out,
                            r"\newcommand{{\{name}}}[1]{{%
  \par\refstepcounter{{{cmd}}}%
  \pdfbookmark[{level}]{{#1}}{{lesson-\theH{cmd}}}%
  {{\normalfont{face}\gtfamily\bfseries\color[HTML]{{{}}}\{size}\noindent #1\par}}}}",
                            lecture.color
                        )
                        .unwrap();
                        continue;
                    }
                    writeln!(out,r"\newcommand{{\{name}}}{{\@startsection{{{cmd}}}{{{level}}}{{\z@}}{{\z@}}{{\z@}}%
  {{\normalfont{face}\gtfamily\bfseries\color[HTML]{{{}}}\{size}}}}}",lecture.color).unwrap();
                }
                out.push_str("\\makeatother\n");
            }
            for (name, rule) in &lecture.rules {
                writeln!(out, r"\newcommand{{\{name}}}{{{rule}}}").unwrap();
            }
            if lecture.has_mark && lecture.running && !out.contains(r"\fancyhead[R]") {
                out.push_str("\\fancyhead[R]{\\small\\gtfamily\\leftmark}\n");
            }
        }
        if document.contains(r"\begin{yuClaim}") {
            out.push_str("\\newcommand{\\yuHeadingFont}{\\headfont}\n");
        }
        Some(out)
    }
}
