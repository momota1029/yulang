//! Structures carried by the article writers before any PDF styling.
use super::{Class, Index, Span, Tex, escape, take_lines, take_text};
use std::{collections::BTreeMap, fmt::Write};
use yu_core::typeset::pdf::mixed::book::{CaptionSettings, FloatSettings, Microtype};

mod counters;
pub(super) mod fonts;
mod styles;

pub(super) fn microtype_package(mode: Microtype) -> &'static str {
    match (mode.protrusion, mode.expansion) {
        (true, true) => "\\usepackage{microtype}\n",
        (true, false) => "\\usepackage[expansion=false]{microtype}\n",
        (false, true) => "\\usepackage[protrusion=false]{microtype}\n",
        (false, false) => "",
    }
}

#[derive(Default)]
pub(super) struct Structure {
    pub ams: Option<Ams>,
    pub cm_accents: bool,
    pub numbered_depth: u8,
    pub document_equations: bool,
    statements: Vec<Statement>,
    counter_prefixes: BTreeMap<String, String>,
    equation_within: Option<String>,
    styles: styles::Styles,
    proof: Option<(String, bool)>,
    last_claim: u32,
    claim_counter: Option<String>,
}

pub(super) struct Ams {
    options: Vec<String>,
    pub(super) japanese: Option<yu_core::typeset::pdf::mixed::book::ArticleJapanese>,
    pub(super) mathtools: bool,
    pub(super) xurl: bool,
    pub(super) size: u8,
    margin: f64,
    leading: f64,
    indent: u8,
    captions: CaptionSettings,
    floats: FloatSettings,
    broken_penalty: i32,
    penalties: super::ParagraphPenalties,
    lines: super::LineSettings,
    ragged_bottom: bool,
    emergency_stretch: f64,
    microtype: yu_core::typeset::pdf::mixed::book::Microtype,
    lmodern: bool,
    sections: bool,
    maketitle: bool,
    unicode_title: bool,
    credits: String,
}

impl Ams {
    pub(super) fn parse(data: &str) -> Result<Self, String> {
        let fields: Vec<_> = data.split_ascii_whitespace().collect();
        let [size, paper, margin, scope, tags, settings @ ..] = fields.as_slice() else {
            return Err("expected AMS article options".into());
        };
        let size = size
            .parse::<u8>()
            .ok()
            .filter(|n| (8..=12).contains(n))
            .ok_or("invalid AMS type size")?;
        let (settings, options) = settings.split_at(settings.len().min(5));
        let (penalties, options) = match options.split_first() {
            Some((field, rest)) if field.starts_with("penalties=") => (
                super::ParagraphPenalties::parse(&field["penalties=".len()..])?,
                rest,
            ),
            _ => (super::ParagraphPenalties::AMS, options),
        };
        let (lines, options) = match options.split_first() {
            Some((field, rest)) if field.starts_with("linecosts=") => (
                super::LineSettings::parse(&field["linecosts=".len()..])?,
                rest,
            ),
            _ => (super::LineSettings::default(), options),
        };
        let (captions, options) = match options.split_first() {
            Some((field, rest)) if field.starts_with("captions=") => {
                (CaptionSettings::parse(&field["captions=".len()..])?, rest)
            }
            _ => (CaptionSettings::default(), options),
        };
        let (floats, options) = match options.split_first() {
            Some((field, rest)) if field.starts_with("floats=") => {
                (FloatSettings::parse(&field["floats=".len()..])?, rest)
            }
            _ => (FloatSettings::default(), options),
        };
        let (japanese, options) = match options.split_first() {
            Some((field, rest)) if field.starts_with("japanese=") => {
                let mode = yu_core::typeset::pdf::mixed::book::ArticleJapanese::parse(
                    &field["japanese=".len()..],
                )?;
                (Some(mode), rest)
            }
            _ => (None, options),
        };
        let (mathtools, options) = match options {
            ["mathtools", rest @ ..] => (true, rest),
            _ => (false, options),
        };
        let (xurl, options) = match options {
            ["xurl", rest @ ..] => (true, rest),
            _ => (false, options),
        };
        let (lmodern, field) = match options {
            [] => (false, None),
            ["lmodern"] => (true, None),
            ["lmodern", mode] => (true, Some(*mode)),
            [mode] => (false, Some(*mode)),
            _ => return Err("invalid AMS text options".into()),
        };
        let microtype = yu_core::typeset::pdf::mixed::book::Microtype::parse(field)?;
        let (leading, indent, broken_penalty, ragged_bottom, emergency_stretch) = match settings {
            [] => (f64::from(size + 2), 12, 10_000, false, 2.),
            [pitch, indent, permit, ragged, extra] => (
                pitch
                    .parse::<f64>()
                    .ok()
                    .filter(|n| (f64::from(size + 2)..=96.).contains(n))
                    .ok_or("invalid AMS leading")?,
                indent
                    .parse::<u8>()
                    .ok()
                    .filter(|&n| n <= 120)
                    .ok_or("invalid AMS indent")?,
                yu_core::typeset::pdf::mixed::book::BreakPolicy::parse_broken_penalty(permit)
                    .ok_or("invalid AMS hyphen policy")?,
                ragged
                    .parse()
                    .map_err(|_| "invalid AMS page bottom alignment")?,
                extra
                    .parse::<f64>()
                    .ok()
                    .filter(|n| (0.0..=14400.).contains(n))
                    .ok_or("invalid AMS emergency stretch")?,
            ),
            _ => return Err("expected AMS spacing options".into()),
        };
        let margin = margin
            .parse::<f64>()
            .ok()
            .filter(|n| (0.0..=80.).contains(n))
            .ok_or("invalid AMS margin")?;
        let mut options = Vec::new();
        if size != 10 {
            options.push(format!("{size}pt"));
        }
        match *paper {
            "a4" => options.push("a4paper".to_owned()),
            "letter" => (),
            _ => return Err("invalid AMS paper".into()),
        }
        match *tags {
            "right" => options.push("reqno".to_owned()),
            "left" => (),
            _ => return Err("invalid AMS tag position".into()),
        }
        let sections = match *scope {
            "section" => true,
            "document" => false,
            _ => return Err("invalid equation numbering".into()),
        };
        Ok(Self {
            options,
            japanese,
            mathtools,
            xurl,
            size,
            margin,
            leading,
            indent,
            captions,
            floats,
            broken_penalty,
            penalties,
            lines,
            ragged_bottom,
            emergency_stretch,
            microtype,
            lmodern,
            sections,
            maketitle: false,
            unicode_title: false,
            credits: String::new(),
        })
    }

    pub(super) fn preamble(&self, engine: &str, fonts: &str, document: &str) -> String {
        let mut class = self.options.clone();
        if self.japanese.is_some() {
            class.push("dvipdfmx".into());
        }
        let options = if class.is_empty() {
            String::new()
        } else {
            format!("[{}]", class.join(","))
        };
        let mut out = format!("% !TeX program = {engine}\n");
        // amsart uses \MakeTextUppercase when available. Primitive
        // \uppercase may change the bytes of UTF-8 titles and running heads.
        if self.japanese.is_some() || (engine == "pdflatex" && self.unicode_title) {
            out.push_str("\\RequirePackage{textcase}\n");
        }
        if self.japanese.is_some() {
            out.push_str("\\RequirePackage{plautopatch}\n");
        }
        writeln!(out, "\\documentclass{options}{{amsart}}").unwrap();
        // amsart initializes its math fonts before xeCJK loads fontspec.
        // A second initialization can leave the abstract without operators.
        if engine == "xelatex" {
            out.push_str("\\usepackage[no-math]{fontspec}\n");
        }
        if !fonts.is_empty() {
            writeln!(out, "{fonts}").unwrap();
        }
        if self.japanese.is_some() {
            out.push_str("\\usepackage[haranoaji,noalphabet]{pxchfon}\n");
        }
        if self.margin > 0. {
            writeln!(out, "\\usepackage[margin={}mm]{{geometry}}", self.margin).unwrap();
        }
        // amsart loads amsmath and supplies the theorem and proof machinery.
        out.push_str("\\usepackage{amssymb,mathtools,bm}\n");
        for (package, markers) in [
            (
                "graphicx",
                &[
                    r"\includegraphics",
                    r"\resizebox",
                    r"\scalebox",
                    r"\rotatebox",
                    r"\reflectbox",
                ][..],
            ),
            ("tikz", &[r"\begin{tikzpicture}", r"\tikz"][..]),
            (
                "booktabs",
                &[
                    r"\toprule",
                    r"\midrule",
                    r"\bottomrule",
                    r"\cmidrule",
                    r"\addlinespace",
                ][..],
            ),
            ("xcolor", &[r"\textcolor", r"\color"][..]),
        ] {
            if markers.iter().any(|s| document.contains(s)) {
                writeln!(out, "\\usepackage{{{package}}}").unwrap();
            }
        }
        out.push_str(microtype_package(self.microtype));
        out.push_str("\\usepackage[hidelinks]{hyperref}\n");
        if self.japanese.is_some() {
            out.push_str("\\usepackage{pxjahyper}\n");
        }
        // Only the last pass of the TeX paragraph breaker uses this glue.
        // A long inline expression can then move to the following line.
        if self.emergency_stretch > 0. {
            writeln!(
                out,
                "\\setlength{{\\emergencystretch}}{{{}em}}",
                self.emergency_stretch
            )
            .unwrap();
        }
        if self.ragged_bottom {
            out.push_str("\\raggedbottom\n");
        }
        // Preserve the class and its section, theorem and proof commands.
        // A TeX export always uses the engine's own line and page search.
        if self.leading != f64::from(self.size + 2) {
            let scale = self.leading / f64::from(self.size + 2);
            let scale = format!("{scale:.8}");
            writeln!(
                out,
                "\\linespread{{{}}}",
                scale.trim_end_matches('0').trim_end_matches('.')
            )
            .unwrap();
        }
        if self.indent != 12 {
            writeln!(out, "\\setlength{{\\normalparindent}}{{{}pt}}", self.indent).unwrap();
            out.push_str("\\setlength{\\parindent}{\\normalparindent}\n");
        }
        let standard = CaptionSettings::default();
        for (name, value, default) in [
            ("captionindent", self.captions.indent, standard.indent),
            ("abovecaptionskip", self.captions.above, standard.above),
            ("belowcaptionskip", self.captions.below, standard.below),
        ] {
            if value != default {
                writeln!(
                    out,
                    "\\setlength{{\\{name}}}{{{}pt}}",
                    f64::from(value) / 1000.
                )
                .unwrap();
            }
        }
        for (name, length) in [
            ("intextsep", self.floats.in_text),
            ("textfloatsep", self.floats.text_float),
            ("floatsep", self.floats.between),
        ] {
            if let Some(value) = length {
                writeln!(
                    out,
                    "\\setlength{{\\{name}}}{{{}pt}}",
                    f64::from(value) / 1000.
                )
                .unwrap();
            }
        }
        if self.broken_penalty != 10_000 {
            writeln!(out, "\\brokenpenalty={}", self.broken_penalty).unwrap();
        }
        super::paragraph_penalties(&mut out, self.penalties, super::ParagraphPenalties::AMS);
        super::line_settings(&mut out, self.lines);
        if self.sections {
            out.push_str("\\numberwithin{equation}{section}\n");
        }
        out
    }

    pub(super) fn credit(&mut self, part: &Span, text: &str) -> Result<bool, String> {
        let command = match part.family {
            "title" | "author" => {
                self.maketitle = true;
                self.unicode_title |=
                    part.family == "title" && (!text.is_ascii() || !part.name.is_ascii());
                let short = optional(&escape(part.name)?);
                format!("{}{short}", part.family)
            }
            "affiliation" | "address" => "address".into(),
            "email" | "date" | "thanks" | "keywords" => part.family.to_owned(),
            role if role.starts_with("subject ") => {
                let year = role[8..]
                    .parse::<u16>()
                    .map_err(|_| "invalid subject year")?;
                format!("subjclass[{year}]")
            }
            _ => return Ok(false),
        };
        writeln!(self.credits, "\\{command}{{{}}}", text.trim()).unwrap();
        Ok(true)
    }

    pub(super) fn front(&self, front: &str, out: &mut String) {
        out.push_str(&self.credits);
        out.push_str(front);
        if self.maketitle {
            out.push_str("\\maketitle\n");
        }
    }
}

struct Statement {
    family: String,
    title: String,
    style: String,
    name: String,
}

// Never interpolate user-supplied commands as environment names. A
// declaration's printed title and counter identity remain independent.
fn environment(title: &str) -> &'static str {
    // A qualified caption such as "Auxiliary Lemma" can still use
    // the ordinary lemma environment. Keep the full caption in the
    // declaration. Only the fixed names below can become TeX commands.
    let noun = title.split_whitespace().next_back().unwrap_or_default();
    match noun.to_ascii_lowercase().as_str() {
        "theorem" | "定理" => "theorem",
        "lemma" | "補題" => "lemma",
        "proposition" | "命題" => "proposition",
        "corollary" | "系" => "corollary",
        "definition" | "定義" => "definition",
        "remark" | "注意" | "注" => "remark",
        "example" | "例" => "example",
        "exercise" | "演習" | "演習問題" | "練習問題" => "exercise",
        "problem" | "問題" => "problem",
        "claim" | "主張" => "claim",
        "assumption" | "仮定" => "assumption",
        "conjecture" | "予想" => "conjecture",
        "notation" | "記法" => "notation",
        "question" | "問" => "question",
        "fact" | "事実" => "fact",
        "observation" | "観察" => "observation",
        "note" | "注記" => "note",
        "property" | "性質" => "property",
        "axiom" | "公理" => "axiom",
        _ => "statement",
    }
}

impl Structure {
    pub(super) fn counter_aliases(&self) -> bool {
        self.statements.iter().any(|s| s.family.contains('@'))
    }

    pub(super) fn titles(&self) -> impl Iterator<Item = char> + '_ {
        self.statements
            .iter()
            .flat_map(|s| s.title.chars())
            .chain(self.proof.iter().flat_map(|(name, _)| name.chars()))
            .chain(self.styles.punctuation())
    }

    // Name the default once. An optional proof heading remains local,
    // even if the first proof in the document has its own title.
    pub(super) fn proof_caption(&mut self, name: &str) -> Tex {
        let (title, _) = self.proof.get_or_insert_with(|| {
            if let Some(s) = name.strip_prefix("bold ") {
                (s.to_owned(), true)
            } else {
                (
                    name.strip_prefix("normal ").unwrap_or("Proof").to_owned(),
                    false,
                )
            }
        });
        escape(title)
    }

    pub(super) fn environment(&mut self, part: &Span, style: &str, claim: bool) -> Tex {
        let title = part.text.trim();
        let family = if claim {
            "claim"
        } else {
            match part.family.split_once('-') {
                Some(("texstar" | "texdoc" | "texsec" | "texchap" | "texalpha", _)) => part.family,
                _ => "",
            }
        };
        let style = self.styles.resolve(style)?;
        if let Some(s) = self
            .statements
            .iter()
            .find(|s| s.family == family && s.title == title && s.style == style)
        {
            return Ok(s.name.clone());
        }
        let stem = environment(title);
        // Preserve an author's definition* next to definition without
        // renaming the numbered sibling. Only add a fixed suffix to a
        // known, generated name. A family key is never interpolated.
        let star = family
            .strip_prefix("texstar-")
            .is_some_and(|s| s.ends_with('*'));
        let mut name = stem.to_owned();
        if star {
            name.push('*');
        }
        let mut n = 0;
        while self.statements.iter().any(|s| s.name == name) {
            n += 1;
            // The environment can also occur in a control word such as
            // \thetheoremA. A digit there would terminate the command.
            name.truncate(stem.len());
            let mut i = n;
            while i > 0 {
                i -= 1;
                name.insert(stem.len(), char::from(b'A' + (i % 26) as u8));
                i /= 26;
            }
            if star {
                name.push('*');
            }
        }
        self.statements.push(Statement {
            family: family.into(),
            title: title.into(),
            style,
            name: name.clone(),
        });
        Ok(name)
    }

    pub(super) fn claim(
        &mut self,
        number: &str,
        env: &str,
        native: bool,
        out: &mut String,
    ) -> Result<(), String> {
        let number = number
            .parse::<u32>()
            .ok()
            .filter(|n| *n < i32::MAX as u32)
            .ok_or("invalid lemma number")?;
        // The numbered JS headings share a sequence even when their
        // titles alternate. The first heading supplies the counter name.
        let env = if native {
            self.claim_counter
                .get_or_insert_with(|| env.to_owned())
                .as_str()
        } else {
            env
        };
        if number != self.last_claim + 1 {
            writeln!(out, "\\setcounter{{{env}}}{{{}}}", number as i32 - 1).unwrap();
        }
        self.last_claim = number;
        Ok(())
    }

    fn ordered(&self) -> Vec<&Statement> {
        // Declare a real counter before its aliases, even when the
        // manuscript opens with a definition and only later a theorem.
        let mut ordered: Vec<_> = self.statements.iter().collect();
        ordered.sort_by_key(|s| (s.family.contains('@'), !s.name.starts_with("theorem")));
        ordered
    }

    pub(super) fn short_appendix(&self) -> String {
        let mut out = String::new();
        let mut counters = std::collections::BTreeSet::new();
        for s in self.ordered() {
            if (s.family.starts_with("texsec-") || s.family.is_empty())
                && counters.insert(s.series())
            {
                let name = &s.name;
                writeln!(
                    out,
                    r"\renewcommand{{\the{name}}}{{\Alph{{section}}.\arabic{{{name}}}}}"
                )
                .unwrap();
            }
        }
        if self.equation_within.is_none() {
            out.push_str("\\renewcommand{\\theequation}{\\Alph{section}.\\arabic{equation}}\n");
        }
        out
    }

    // Map a source counter onto the declaration that owns it in the
    // exported document. This can be "theorem" even if Yu calls it "thm".
    // Neither the key nor a user-supplied option is a TeX control name.
    pub(super) fn cleveref(
        &self,
        out: &mut String,
        names: &super::super::scene::references::names::Names,
    ) -> Result<(), String> {
        use super::super::scene::references::names::counter;
        let options: Vec<_> = [
            (names.linked, "nameinlink"),
            (names.capitalize, "capitalise"),
            (names.full, "noabbrev"),
            (names.unsorted && names.uncompressed, "nosort"),
            (names.unsorted && !names.uncompressed, "compress"),
            (!names.unsorted && names.uncompressed, "sort"),
        ]
        .into_iter()
        .filter_map(|(on, key)| on.then_some(key))
        .collect();
        out.push_str(r"\usepackage");
        if !options.is_empty() {
            write!(out, "[{}]", options.join(",")).unwrap();
        }
        out.push_str("{cleveref}\n");
        // cleveref supplies its language defaults at \begin{document}.
        // Declare only the separators explicitly chosen by the author.
        for (key, text) in &names.conjunctions {
            writeln!(
                out,
                r"\newcommand{{\cref{key}conjunction}}{{{}}}",
                escape(text)?
            )
            .unwrap();
        }
        // Leaving a variant unspecified matters. cleveref will derive it
        // from the other form, grouping its initial token in the process.
        let mut declare = |env: &str, key: &str, synthesize: bool| -> Result<(), String> {
            for (cmd, forms) in [("crefname", &names.entries), ("Crefname", &names.capitals)] {
                let fallback;
                let (one, many) = if let Some(pair) = forms.get(key) {
                    pair
                } else if synthesize {
                    let upper = cmd == "Crefname";
                    fallback = (
                        names.prefix(upper, key, false),
                        names.prefix(upper, key, true),
                    );
                    &fallback
                } else {
                    continue;
                };
                writeln!(
                    out,
                    r"\{cmd}{{{env}}}{{{}}}{{{}}}",
                    escape(one)?,
                    escape(many)?
                )
                .unwrap();
            }
            Ok(())
        };
        for key in names
            .entries
            .keys()
            .chain(names.capitals.keys())
            .collect::<std::collections::BTreeSet<_>>()
        {
            if matches!(
                key.as_str(),
                "chapter"
                    | "section"
                    | "subsection"
                    | "subsubsection"
                    | "equation"
                    | "figure"
                    | "table"
                    | "part"
            ) {
                declare(key, key, false)?;
            }
        }
        let mut owners = std::collections::BTreeSet::new();
        for s in self.ordered() {
            if s.family.starts_with("texstar-") || !owners.insert(&s.family) {
                continue;
            }
            let key = counter(&s.family);
            if names.entries.contains_key(key) || names.capitals.contains_key(key) {
                declare(&s.name, key, false)?;
            } else if !key.is_empty()
                && (s.name != environment(&s.title) || s.family.contains('@') && key != s.name)
            {
                // Theorem A and Theorem 1.1 can have different counters
                // but the same caption. cleveref has no defaults for a
                // renamed environment. Match the PDF writer's names.
                declare(&s.name, key, true)?;
            }
        }
        Ok(())
    }

    pub(super) fn declare(
        &self,
        out: &mut String,
        class: Class,
        page: Option<&super::ArticlePage>,
    ) -> Result<(), String> {
        self.styles.declare(out);
        if let Some((caption, bold)) = &self.proof
            && (caption != "Proof" || *bold)
        {
            let text = escape(caption)?;
            let name = if *bold {
                format!(r"\textbf{{{text}}}")
            } else {
                text
            };
            writeln!(out, r"\renewcommand{{\proofname}}{{{name}}}").unwrap();
        }
        let mut counters = BTreeMap::new();
        let mut aliases = BTreeMap::new();
        let mut style = "plain";
        for s in self.ordered() {
            let name = &s.name;
            let title = escape(&s.title)?;
            let family = s.series();
            if family == "claim"
                && let (Some(page), Some(owner)) = (page, &self.claim_counter)
            {
                page.declare_named_claim(out, name, &title, owner);
                continue;
            }
            if style != s.style {
                style = &s.style;
                writeln!(out, "\\theoremstyle{{{style}}}").unwrap();
            }
            if family.starts_with("texstar-") {
                writeln!(out, "\\newtheorem*{{{name}}}{{{title}}}").unwrap();
            } else if let Some(owner) = counters.get(family) {
                // Only generated, alphabetic environment names enter the
                // declarations. The alias in the source is a lookup key.
                if let Some(alias) = aliases.get(&s.family) {
                    writeln!(out, "\\newtheorem{{{name}}}[{alias}]{{{title}}}").unwrap();
                } else if s.family.contains('@') {
                    aliases.insert(&s.family, name);
                    writeln!(out, "\\newaliascnt{{{name}}}{{{owner}}}").unwrap();
                    writeln!(out, "\\newtheorem{{{name}}}[{name}]{{{title}}}").unwrap();
                    writeln!(out, "\\aliascntresetthe{{{name}}}").unwrap();
                } else {
                    writeln!(out, "\\newtheorem{{{name}}}[{owner}]{{{title}}}").unwrap();
                }
            } else {
                counters.insert(family, name);
                // A fragment might use only aliases. Let its first
                // environment own the counter instead of inventing one.
                if s.family.contains('@') {
                    aliases.insert(&s.family, name);
                }
                let within = if family.starts_with("texsec-")
                    || family.is_empty() && class == Class::Article
                {
                    "[section]"
                } else if (family.is_empty() || family.starts_with("texchap-"))
                    && class != Class::Article
                {
                    "[chapter]"
                } else {
                    ""
                };
                writeln!(out, "\\newtheorem{{{name}}}{{{title}}}{within}").unwrap();
                if family.starts_with("texalpha-") {
                    writeln!(out, "\\renewcommand{{\\the{name}}}{{\\Alph{{{name}}}}}").unwrap();
                } else if let Some(series) = family.strip_prefix("texdoc-") {
                    self.declare_counter(out, series, name);
                }
            }
        }
        if style != "plain" {
            out.push_str("\\theoremstyle{plain}\n");
        }
        self.check_counters(&counters)
    }
}

impl Statement {
    fn series(&self) -> &str {
        self.family
            .split_once('@')
            .map_or(self.family.as_str(), |p| p.0)
    }
}

#[test]
fn counter_aliases_keep_distinct_labels_and_share_one_section_reset() {
    use super::super::scene::references::names::{Names, counter};
    let mut manuscript = Structure::default();
    let spans = super::parse(concat!(
        "theorem-start 1 texsec-thm@defn\nd\n|Definition\n",
        "theorem-start 1 texsec-thm@defn\na\n|Axiom\n",
        "theorem-start 1 texsec-thm\nbody\n|Theorem\n",
        "theorem-start 1 texsec-thm@weird-name\napp\n|Lemma\n"
    ))
    .unwrap();
    for p in &spans {
        manuscript.environment(p, "plain", false).unwrap();
    }
    assert_eq!(counter("texsec-thm@defn"), "defn");
    assert!(manuscript.counter_aliases());
    let mut names = Names::default();
    names
        .read("ref-name defn\tdefinition\tdefinitions")
        .unwrap();
    let mut tex = String::new();
    manuscript.cleveref(&mut tex, &names).unwrap();
    manuscript.declare(&mut tex, Class::Article, None).unwrap();
    assert_eq!(tex.matches("[section]").count(), 1, "{tex}");
    assert!(tex.contains(r"\newtheorem{theorem}{Theorem}[section]"));
    assert!(tex.contains(
        r"\newaliascnt{definition}{theorem}
\newtheorem{definition}[definition]{Definition}
\aliascntresetthe{definition}"
    ));
    assert!(tex.contains(r"\newtheorem{axiom}[definition]{Axiom}"));
    assert!(tex.contains(r"\crefname{definition}{definition}{definitions}"));
    assert!(tex.contains(r"\newaliascnt{lemma}{theorem}"));
    assert!(!tex.contains(r"\newaliascnt{weird-name}"));
    assert_eq!(
        manuscript
            .short_appendix()
            .matches(r"\Alph{section}")
            .count(),
        2
    );
}

#[test]
fn cleveref_conjunctions_export_only_literal_overrides() {
    use super::super::scene::references::names::Names;
    let mut names = Names::default();
    names
        .read("ref-style\tpair= & \tmiddle=，\trange=から")
        .unwrap();
    let mut tex = String::new();
    Structure::default().cleveref(&mut tex, &names).unwrap();
    assert!(
        tex.contains(r"\newcommand{\crefpairconjunction}{ \& }"),
        "{tex}"
    );
    assert!(tex.contains(r"\newcommand{\crefmiddleconjunction}{，}"));
    assert!(tex.contains(r"\newcommand{\crefrangeconjunction}{から}"));
    assert!(!tex.contains("creflastconjunction"));
    assert!(!tex.contains("groupconjunction"));
}

#[test]
fn cleveref_keeps_specified_and_automatic_forms_distinct() {
    use super::super::scene::references::names::Names;
    let mut names = Names::default();
    names.read("ref-name table\tTable\tTables").unwrap();
    names
        .read("ref-name figure\tPanel\tPanels\tcapital")
        .unwrap();
    let mut tex = String::new();
    Structure::default().cleveref(&mut tex, &names).unwrap();
    assert!(tex.contains(r"\crefname{table}{Table}{Tables}"));
    assert!(!tex.contains(r"\Crefname{table}"));
    assert!(tex.contains(r"\Crefname{figure}{Panel}{Panels}"));
    assert!(!tex.contains(r"\crefname{figure}"));
}

#[test]
fn cleveref_names_belong_to_the_counter_even_with_duplicate_captions() {
    use super::super::scene::references::names::Names;
    let mut manuscript = Structure::default();
    let spans = super::parse(concat!(
        "theorem-start 1 texalpha-introthm\nintro\n|Theorem\n",
        "theorem-start 1 texsec-theorem\nsub\n|Lemma\n",
        "theorem-start 1 texsec-theorem\nbody\n|Theorem\n",
        "theorem-start 1 texalpha-appendix\napp\n|Theorem\n"
    ))
    .unwrap();
    let mut register = |i: usize| manuscript.environment(&spans[i], "plain", false).unwrap();
    let intro = register(0);
    let lemma = register(1);
    let body = register(2);
    let appendix = register(3);
    let mut names = Names::default();
    names
        .read("ref-name introthm\tmain result\tmain results")
        .unwrap();
    names
        .read("ref-name introthm\tMain result\tMain results\tcapital")
        .unwrap();
    names.read("ref-name appendix\t付録定理\t付録定理").unwrap();
    let mut tex = String::new();
    manuscript.cleveref(&mut tex, &names).unwrap();
    manuscript.declare(&mut tex, Class::Article, None).unwrap();
    assert_ne!(intro, body);
    assert!(tex.contains(&format!(r"\newtheorem{{{lemma}}}[{body}]{{Lemma}}")));
    assert!(tex.contains(&format!(
        r"\Crefname{{{intro}}}{{Main result}}{{Main results}}"
    )));
    assert!(
        tex.contains(&format!(r"\crefname{{{body}}}{{theorem}}{{theorems}}")),
        "{tex}"
    );
    assert!(tex.contains(&format!(r"\Crefname{{{body}}}{{Theorem}}{{Theorems}}")));
    assert_eq!(tex.matches(r"\crefname{").count(), 3);
    assert!(tex.contains(&format!(r"\crefname{{{appendix}}}{{付録定理}}{{付録定理}}")));
    assert!(appendix.bytes().all(|b| b.is_ascii_alphabetic()));
    assert!(tex.contains(&format!(
        r"\renewcommand{{\the{appendix}}}{{\Alph{{{appendix}}}}}"
    )));
}

pub(super) fn front_text(spans: &mut &[Span], index: &mut Index, centered: bool) -> Tex {
    let mut text = take_lines(spans, index, centered)?;
    while let [start, rest @ ..] = *spans
        && start.kind == "thanks-start"
    {
        *spans = rest;
        // \thanks uses the class's own footnote size and line spacing.
        let metrics = index.metrics.take();
        let note = take_lines(spans, index, true)?;
        index.metrics = metrics;
        let [end, rest @ ..] = *spans else {
            return Err("unclosed title note".into());
        };
        if end.kind != "thanks-end" {
            return Err("expected an inline title note".into());
        }
        *spans = rest;
        write!(text, r"\thanks{{{note}}}").unwrap();
        text.push_str(&take_lines(spans, index, centered)?);
    }
    Ok(text)
}

// Group a closing bracket inside an optional argument. escape() has
// already protected TeX control characters in strings.
pub(super) fn optional(title: &str) -> String {
    match title {
        "" => String::new(),
        t if t.contains(']') => format!("[{{{t}}}]"),
        t => format!("[{t}]"),
    }
}

pub(super) fn note(
    spans: &mut &[Span],
    index: &mut Index,
    title: &str,
    proof: Option<(&str, bool)>,
) -> Tex {
    // The first body paragraph is already begun by the environment.
    if let [p, tail @ ..] = *spans
        && p.kind == "paragraph"
        && p.family.is_empty()
    {
        *spans = tail;
    }
    let mut title = if let [start, tail @ ..] = *spans
        && start.kind == "note-start"
    {
        *spans = tail;
        let text = take_text(spans, index)?;
        let [end, tail @ ..] = *spans else {
            return Err("unclosed environment title".into());
        };
        if end.kind != "note-end" {
            return Err("expected inline environment title".into());
        }
        *spans = tail;
        text
    } else {
        escape(title.trim())?
    };
    if let Some((caption, upright)) = proof {
        // Keep an explicitly upright title even if its words match the
        // class default. The environment supplies its own punctuation.
        if upright {
            return Ok(format!(r"[\textup{{{title}}}]"));
        }
        // amsthm still adds a period to an explicitly empty heading.
        // Omitting [] here would put the class's default proof name back.
        if title == "." {
            return Ok("[]".to_owned());
        }
        if title.ends_with('.') {
            title.pop();
        }
        if title == caption {
            title.clear();
        }
        // amsthm reads the optional argument twice. The outer group
        // disappears when proof passes its title to \item[...].
        if title.contains(']') {
            return Ok(format!("[{{{{{title}}}}}]"));
        }
    }
    // An opening citation is part of the proof, never its optional title.
    if title.is_empty()
        && spans.first().is_some_and(|s| {
            s.kind == "text" && s.text.trim_start().starts_with('[') || s.kind == "citation"
        })
    {
        return Ok("{}".to_owned());
    }
    Ok(optional(&title))
}
