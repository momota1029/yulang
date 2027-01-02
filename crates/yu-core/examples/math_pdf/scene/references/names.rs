//! Resolve a typed reference from the destination's counter, including
//! forward references and statements that share one counter.
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub(crate) struct Names {
    pub linked: bool,
    pub capitalize: bool,
    pub full: bool,
    pub unsorted: bool,
    pub uncompressed: bool,
    pub theorem_equations: bool,
    pub conjunctions: BTreeMap<&'static str, String>,
    pub entries: BTreeMap<String, (String, String)>,
    pub capitals: BTreeMap<String, (String, String)>,
}

pub(crate) fn counter(family: &str) -> &str {
    match family.split_once('-') {
        Some(("texdoc" | "texsec" | "texchap" | "texalpha", owner)) => {
            owner.split_once('@').map_or(owner, |(_, alias)| alias)
        }
        _ => family,
    }
}

pub(crate) fn capital(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        Some(first) => format!("{}{}", first.to_uppercase(), chars.as_str()),
        None => String::new(),
    }
}

impl Names {
    pub fn read(&mut self, command: &str) -> Result<(), &'static str> {
        if let Some(data) = command.strip_prefix("ref-name ") {
            let mut parts = data.split('\t');
            let mut field = || {
                parts
                    .next()
                    .filter(|s| !s.trim().is_empty() && !s.chars().any(char::is_control))
                    .ok_or("missing reference name")
            };
            let key = field()?;
            let pair = (field()?.to_owned(), field()?.to_owned());
            let forms = match parts.next() {
                None => &mut self.entries,
                Some("capital") => &mut self.capitals,
                _ => return Err("unknown reference name form"),
            };
            if parts.next().is_some() || forms.contains_key(key) {
                return Err("duplicate or extra reference name");
            }
            forms.insert(key.to_owned(), pair);
            return Ok(());
        }
        // A tab separates the style switches from literal conjunctions.
        // Spaces at either end of the value are part of the document.
        let mut fields = command.split('\t');
        let mut flags = fields.next().unwrap_or_default().split_ascii_whitespace();
        if flags.next() != Some("ref-style") {
            return Err("invalid reference settings");
        }
        for flag in flags {
            match flag {
                "linked" => self.linked = true,
                "capitalize" => self.capitalize = true,
                "full" => self.full = true,
                "unsorted" => self.unsorted = true,
                "uncompressed" => self.uncompressed = true,
                "theorem-equations" => self.theorem_equations = true,
                _ => return Err("invalid reference option"),
            }
        }
        for field in fields {
            let (key, value) = field
                .split_once('=')
                .ok_or("missing reference conjunction")?;
            let key = ["pair", "middle", "last", "range"]
                .into_iter()
                .find(|&k| k == key)
                .ok_or("unknown reference conjunction")?;
            if value.is_empty()
                || value.chars().any(char::is_control)
                || self.conjunctions.contains_key(key)
            {
                return Err("empty, invalid or duplicate reference conjunction");
            }
            self.conjunctions.insert(key, value.into());
        }
        Ok(())
    }

    pub(crate) fn prefix(&self, upper: bool, family: &str, plural: bool) -> String {
        self.name(upper, family, plural).0
    }

    // cleveref's other variant applies MakeUppercase/MakeLowercase to
    // the initial token in a group. Even an already capitalized initial
    // loses its pair kern there. Explicitly named forms keep the kern.
    fn name(&self, upper: bool, family: &str, plural: bool) -> (String, bool) {
        let key = counter(family);
        let (direct, other) = if upper {
            (&self.capitals, &self.entries)
        } else {
            (&self.entries, &self.capitals)
        };
        if let Some((one, many)) = direct.get(key) {
            return (if plural { many } else { one }.to_owned(), false);
        }
        if let Some((one, many)) = other.get(key) {
            let text = if plural { many } else { one };
            if upper {
                return (capital(text), true);
            }
            if self.capitalize {
                return (text.clone(), false);
            }
            let mut chars = text.chars();
            let first = chars.next().expect("non-empty reference name");
            return (format!("{}{}", first.to_lowercase(), chars.as_str()), true);
        }
        let mut noun = {
            let name = match key {
                "figure" if !self.full && !upper => {
                    if plural {
                        "figs."
                    } else {
                        "fig."
                    }
                }
                "equation" if !self.full && !upper => {
                    if plural {
                        "eqs."
                    } else {
                        "eq."
                    }
                }
                "subsection" | "subsubsection" => "section",
                other => other,
            };
            if plural && !name.ends_with('.') {
                format!("{name}s")
            } else {
                name.to_owned()
            }
        };
        if upper || self.capitalize {
            noun = capital(&noun);
        }
        (noun, false)
    }
}

use super::{Index, Label};

/// The TeX writer needs the original keys in source order, even where
/// only the ends of a range will be visible in the PDF.
pub(crate) fn keys(list: &str) -> impl Iterator<Item = Result<&str, String>> {
    list.split(',').map(|s| {
        let key = s.trim();
        if key.is_empty() {
            Err("empty reference in list".to_owned())
        } else {
            Ok(key)
        }
    })
}

type Number<'a> = (String, &'a Label<'a>);
pub(crate) struct Part<'a> {
    pub text: String,
    pub target: Option<&'a Label<'a>>,
    pub separate_initial: bool,
    // Byte offset of the upright equation tag within a possibly linked name.
    upright_from: Option<usize>,
}

impl<'a> Part<'a> {
    fn new(text: String, target: Option<&'a Label<'a>>) -> Self {
        Self {
            text,
            target,
            separate_initial: false,
            upright_from: None,
        }
    }

    pub fn runs(&self, face: usize) -> impl Iterator<Item = (&str, usize)> {
        // amsmath and cleveref apply \textup to the parentheses and
        // number only. Keep the name, weight and link boundaries intact.
        let split = match (face, self.upright_from) {
            (2, Some(at)) => at,
            _ => self.text.len(),
        };
        let (name, tag) = self.text.split_at(split);
        [(name, face), (tag, 0)]
            .into_iter()
            .filter(|(s, _)| !s.is_empty())
    }
}

fn consecutive(left: &Number<'_>, right: &Number<'_>) -> bool {
    fn split<'a>((value, target): &'a Number<'_>) -> Option<(&'a str, u32)> {
        // Only document theorem series can attach a literal prefix to
        // the decimal counter. A custom equation tag is still opaque.
        let (prefix, last) = if target.family.starts_with("texdoc-") {
            let n = value.bytes().take_while(u8::is_ascii_alphabetic).count();
            value.split_at(n)
        } else {
            value.rsplit_once('.').unwrap_or(("", value))
        };
        Some((prefix, last.parse().ok()?))
    }
    matches!((split(left), split(right)), (Some((a,n)),Some((b,m))) if a == b && n.checked_add(1) == Some(m))
}

impl Names {
    // English cleveref binds "and" and "to" to the following target.
    // cleveref copies explicit pair and middle conjunctions across
    // families. For the last group it prefixes the literal with ", ".
    fn conjunction(&self, index: usize, total: usize, groups: bool) -> String {
        let (key, default) = match (index, total) {
            (_, 2) => ("pair", " and\u{a0}"),
            (i, n) if i + 1 < n => ("middle", ", "),
            _ if groups => ("last", ", and\u{a0}"),
            _ => ("last", " and\u{a0}"),
        };
        match self.conjunctions.get(key) {
            Some(text) if groups && key == "last" => format!(", {text}"),
            Some(text) => text.clone(),
            None => default.into(),
        }
    }
}

// A user-defined theorem counter does not enter cleveref's list of
// enclosing divisions. Its printed prefix remains part of the link,
// but only the local equation counter participates in comparisons.
fn local_equation((number, _): &Number<'_>) -> Option<u32> {
    let (parent, local) = number.split_once('.')?;
    let digits = parent.trim_start_matches(|c: char| c.is_ascii_alphabetic());
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    local.parse().ok()
}

fn ranges(numbers: &[Number<'_>], compress: bool, local: bool) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < numbers.len() {
        let mut end = i;
        if compress {
            while end + 1 < numbers.len()
                && (numbers[end].1.command == numbers[end + 1].1.command
                    || if local {
                        let n = local_equation(&numbers[end]).unwrap();
                        let m = local_equation(&numbers[end + 1]).unwrap();
                        n == m || n.checked_add(1) == Some(m)
                    } else {
                        consecutive(&numbers[end], &numbers[end + 1])
                    })
            {
                end += 1;
            }
        }
        // Two consecutive labels stay separate. Repeated references
        // to just one destination yield a single, singular reference.
        if end == i + 1 && numbers[i].1.command != numbers[end].1.command {
            end = i;
        }
        let last = if numbers[end].1.command == numbers[i].1.command {
            i
        } else {
            end
        };
        out.push((i, last));
        i = end + 1;
    }
    out
}

fn append<'a>(
    out: &mut Vec<Part<'a>>,
    value: &Number<'a>,
    prefix: String,
    parens: bool,
    linked: bool,
) {
    let (number, target) = value;
    if linked {
        let text = if parens {
            format!("{prefix}({number})")
        } else {
            format!("{prefix}{number}")
        };
        let mut part = Part::new(text, Some(target));
        part.upright_from = parens.then_some(prefix.len());
        out.push(part);
        return;
    }
    if !prefix.is_empty() {
        out.push(Part::new(prefix, None));
    }
    let start = out.len();
    if parens {
        out.push(Part::new("(".into(), None));
    }
    out.push(Part::new(number.clone(), Some(target)));
    if parens {
        out.push(Part::new(")".into(), None));
        for part in &mut out[start..] {
            part.upright_from = Some(0);
        }
    }
}

impl Index<'_> {
    /// Link boundaries belong to the reference itself, including the
    /// optional name, and excluding separators and surrounding prose.
    pub fn parts(&self, op: &str, value: &str) -> Result<Vec<Part<'_>>, String> {
        let mut parts = Vec::new();
        if matches!(op, "plain-number" | "plain-name") {
            let kind = if op == "plain-name" {
                "named"
            } else {
                "number-ref"
            };
            return Ok(vec![Part::new(self.link(kind, value)?.0, None)]);
        }
        if op == "paren-ref" {
            append(
                &mut parts,
                &self.link("number-ref", value)?,
                String::new(),
                true,
                false,
            );
            return Ok(parts);
        }
        if !matches!(op, "Cref" | "cref") {
            let (text, target) = self.link(op, value)?;
            return Ok(vec![Part::new(text, Some(target))]);
        }
        // Sort by the actual position of the numbered object. This also
        // orders 1.9 before 1.10 and keeps appendices after the last chapter.
        let mut groups: Vec<(&str, Vec<Number<'_>>)> = Vec::new();
        let mut indices = BTreeMap::new();
        for key in keys(value) {
            let pair = self.link("number-ref", key?)?;
            let kind = counter(pair.1.family);
            let index = if self.names.unsorted {
                groups.len() - usize::from(groups.last().is_some_and(|g| g.0 == kind))
            } else {
                *indices.entry(kind).or_insert(groups.len())
            };
            if index == groups.len() {
                groups.push((kind, vec![]));
            }
            groups[index].1.push(pair);
        }
        let count = groups.len();
        for (g, (kind, mut numbers)) in groups.into_iter().enumerate() {
            let local = self.names.theorem_equations
                && kind == "equation"
                && numbers.len() > 1
                && numbers.iter().all(|n| local_equation(n).is_some());
            if !self.names.unsorted {
                if local {
                    // Keep input order for equal local values in different statements.
                    numbers.sort_by_key(local_equation);
                } else {
                    numbers.sort_by_key(|n| n.1.command);
                }
            }
            let spans = ranges(&numbers, !self.names.uncompressed, local);
            let plural = spans.len() > 1 || spans[0].0 != spans[0].1;
            let (name, separate_initial) = self.names.name(g == 0 && op == "Cref", kind, plural);
            if g != 0 {
                parts.push(Part::new(self.names.conjunction(g, count, true), None));
            }
            for (i, &(first, last)) in spans.iter().enumerate() {
                if i != 0 {
                    parts.push(Part::new(
                        self.names.conjunction(i, spans.len(), false),
                        None,
                    ));
                }
                // Without an enclosing division a starred theorem has
                // only its caption. Never print the internal family.
                let prefix = if i == 0 && !kind.starts_with("texstar-") {
                    format!("{name}\u{a0}")
                } else {
                    String::new()
                };
                let eq = kind == "equation";
                let start = parts.len();
                append(&mut parts, &numbers[first], prefix, eq, self.names.linked);
                parts[start].separate_initial = i == 0 && separate_initial;
                if first != last {
                    let range = self
                        .names
                        .conjunctions
                        .get("range")
                        .map_or(" to\u{a0}", String::as_str);
                    parts.push(Part::new(range.into(), None));
                    append(
                        &mut parts,
                        &numbers[last],
                        String::new(),
                        eq,
                        self.names.linked,
                    );
                }
            }
        }
        Ok(parts)
    }
}

#[test]
fn reference_terms_follow_the_counter_in_both_cases() {
    let mut names = Names::default();
    assert_eq!(names.prefix(true, "texsec-theorem", false), "Theorem");
    assert_eq!(names.prefix(false, "equation", false), "eq.");
    names.read("ref-style full linked").unwrap();
    assert_eq!(names.prefix(false, "equation", false), "equation");
    assert!(names.linked);
    names.read("ref-name theorem\t定理\t定理").unwrap();
    assert_eq!(names.prefix(true, "texchap-theorem", false), "定理");
    assert!(names.read("ref-name section\t\tSections").is_err());
    assert!(names.read("ref-style raw").is_err());
    assert!(names.read("ref-name theorem\ta\tb").is_err());
    names.read("ref-name table\tTable\tTables").unwrap();
    assert_eq!(names.name(true, "table", true), ("Tables".into(), true));
    assert_eq!(names.name(false, "table", false), ("Table".into(), false));
    names.read("ref-name table\tTab.\tTabs.\tcapital").unwrap();
    assert_eq!(names.name(true, "table", false), ("Tab.".into(), false));
    assert!(names.read("ref-name table\ta\tb\tcapital").is_err());
    assert!(names.read("ref-name figure\tF\tFs\tother").is_err());
    names
        .read("ref-name figure\tPanel\tPanels\tcapital")
        .unwrap();
    assert_eq!(names.name(false, "figure", true), ("panels".into(), true));
    names.read("ref-style capitalize").unwrap();
    assert_eq!(names.name(false, "figure", false), ("Panel".into(), false));
}

#[test]
fn theorem_equations_use_local_values_for_cleveref_order() {
    let source = concat!(
        "layout ref-name equation\t式\t式\n",
        "layout ref-style\tpair=と\trange=から\n",
        "paragraph\nanchor equation a\ntag (Ex1.1)\ndisplay a\n",
        "anchor equation b\ntag (Ex1.2)\ndisplay b\n",
        "anchor equation c\ntag (Ex1.3)\ndisplay c\n",
        "anchor equation d\ntag (Ex2.1)\ndisplay d\n",
    );
    let mut index = Index::read(source).unwrap();
    let render = |index: &Index<'_>, keys| {
        index
            .parts("Cref", keys)
            .unwrap()
            .into_iter()
            .map(|p| p.text)
            .collect::<String>()
    };
    assert_eq!(render(&index, "b,d"), "式\u{a0}(Ex1.2)と(Ex2.1)");
    index.names.read("ref-style theorem-equations").unwrap();
    assert_eq!(render(&index, "b,d"), "式\u{a0}(Ex2.1)と(Ex1.2)");
    assert_eq!(render(&index, "d,a"), "式\u{a0}(Ex2.1)と(Ex1.1)");
    assert_eq!(render(&index, "c,d,b"), "式\u{a0}(Ex2.1)から(Ex1.3)");
    index.names.read("ref-style unsorted").unwrap();
    assert_eq!(render(&index, "b,d"), "式\u{a0}(Ex1.2)と(Ex2.1)");
}

#[test]
fn prefixes_stay_with_their_numbers_when_sorting_and_compressing() {
    let source = concat!(
        "layout ref-name claim\t項目\t項目\n",
        "layout ref-style\tpair=と\trange=から\n",
        "paragraph\nanchor texdoc-claim a\nheading 例 Ex9\n",
        "paragraph\nanchor texdoc-claim b\nheading 定理 Ex10\n",
        "paragraph\nanchor texdoc-claim c\nheading 補題 Ex11\n",
        "paragraph\nanchor texdoc-claim d\nheading 補題 P12\n",
    );
    let index = Index::read(source).unwrap();
    let text: String = index
        .parts("Cref", "a,c,b,d")
        .unwrap()
        .into_iter()
        .map(|p| p.text)
        .collect();
    assert_eq!(text, "項目\u{a0}Ex9からEx11とP12");
}

#[test]
fn literal_conjunctions_keep_live_ranges_and_family_boundaries() {
    let source = concat!(
        "layout ref-style linked\tpair=および\tmiddle=，\tlast=，および\trange=から\n",
        "layout ref-name thm\t定理\t定理\n",
        "paragraph\nanchor texsec-thm a\nheading Theorem 1.1\n",
        "paragraph\nanchor texsec-thm b\nheading Theorem 1.2\n",
        "paragraph\nanchor texsec-thm c\nheading Theorem 1.3\n",
        "paragraph\nanchor texsec-thm d\nheading Theorem 2.1\n",
        "paragraph\nanchor section s\nheading 4. Title\n",
        "paragraph\nanchor equation e\ntag (8)\ndisplay x\n",
    );
    let index = Index::read(source).unwrap();
    let render = |keys| {
        let parts = index.parts("Cref", keys).unwrap();
        parts.into_iter().map(|p| p.text).collect::<String>()
    };
    assert_eq!(render("a,d"), "定理\u{a0}1.1および2.1");
    assert_eq!(render("a,c,d"), "定理\u{a0}1.1，1.3，および2.1");
    assert_eq!(render("a,b,c,d"), "定理\u{a0}1.1から1.3および2.1");
    assert_eq!(
        render("a,c,s"),
        "定理\u{a0}1.1および1.3およびsection\u{a0}4"
    );
    assert_eq!(
        render("a,s,e"),
        "定理\u{a0}1.1，section\u{a0}4, ，およびeq.\u{a0}(8)"
    );
    let parts = index.parts("Cref", "b,c,a").unwrap();
    assert_eq!(parts.iter().filter(|p| p.target.is_some()).count(), 2);
    assert!(parts.iter().any(|p| p.text == "から" && p.target.is_none()));
    let mut names = Names::default();
    names.read("ref-style\tpair= or ").unwrap();
    assert_eq!(names.conjunction(1, 2, false), " or ");
    assert_eq!(names.conjunction(1, 2, true), " or ");
    assert_eq!(names.conjunction(1, 3, true), ", ");
    assert_eq!(names.conjunction(2, 3, true), ", and\u{a0}");
    assert_eq!(names.conjunction(2, 3, false), " and\u{a0}");
    assert!(names.read("ref-style\tpair=again").is_err());
    assert!(names.read("ref-style\texternal=bad").is_err());
    assert!(names.read("ref-style\trange=text\nextra").is_err());
}

#[test]
fn only_equation_tags_in_italic_references_are_upright() {
    let mut labels = Index::read("paragraph\nanchor equation e\ntag (5)\ndisplay x\n").unwrap();
    let runs = |labels: &Index<'_>, op, face| {
        let mut result = (String::new(), String::new());
        for part in labels.parts(op, "e").unwrap() {
            for (s, slot) in part.runs(face) {
                if slot == face {
                    result.0.push_str(s);
                } else {
                    assert_eq!(slot, 0);
                    result.1.push_str(s);
                }
            }
        }
        result
    };
    assert_eq!(runs(&labels, "paren-ref", 2), ("".into(), "(5)".into()));
    assert_eq!(runs(&labels, "cref", 2), ("eq.\u{a0}".into(), "(5)".into()));
    assert_eq!(runs(&labels, "number-ref", 2), ("5".into(), "".into()));
    labels.names.read("ref-style linked full").unwrap();
    assert_eq!(
        runs(&labels, "Cref", 2),
        ("Equation\u{a0}".into(), "(5)".into())
    );
    assert_eq!(
        runs(&labels, "Cref", 1),
        ("Equation\u{a0}(5)".into(), "".into())
    );
}

#[test]
fn lists_are_sorted_by_destination_and_keep_independent_links() {
    let source = concat!(
        "layout ref-name thm\tclaim\tclaims\n",
        "paragraph\nanchor texsec-thm a\nheading Lemma 2.9\n",
        "paragraph\nanchor texsec-thm b\nheading Theorem 2.10\n",
        "paragraph\nanchor texsec-thm c\nheading Theorem 2.11\n",
        "paragraph\nanchor texsec-thm d\nheading Theorem 3.1\n",
        "paragraph\nanchor section s\nheading 4. Test\n",
        "paragraph\nanchor equation e\ntag (5)\ndisplay x\n"
    );
    let mut labels = Index::read(source).unwrap();
    fn render(index: &Index<'_>, list: &str) -> (String, Vec<(String, usize)>) {
        let parts = index.parts("Cref", list).unwrap();
        let text = parts.iter().map(|p| p.text.as_str()).collect();
        let targets = parts
            .into_iter()
            .filter_map(|p| p.target.map(|l| (p.text, l.paragraph)))
            .collect();
        (text, targets)
    }
    let list = "c, s, a, e, b";
    assert!(labels.parts("Cref", list).unwrap()[0].separate_initial);
    assert!(!labels.parts("cref", list).unwrap()[0].separate_initial);
    let (text, targets) = render(&labels, list);
    assert_eq!(
        text,
        "Claims\u{a0}2.9 to\u{a0}2.11, section\u{a0}4, and\u{a0}eq.\u{a0}(5)"
    );
    assert_eq!(
        targets,
        vec![
            ("2.9".into(), 0),
            ("2.11".into(), 2),
            ("4".into(), 4),
            ("5".into(), 6)
        ]
    );
    assert_eq!(render(&labels, "a,a").0, "Claim\u{a0}2.9");
    assert_eq!(
        render(&labels, "b,c,d").0,
        "Claims\u{a0}2.10, 2.11 and\u{a0}3.1"
    );
    labels.names.read("ref-style linked full").unwrap();
    let linked = labels.parts("Cref", list).unwrap();
    assert!(linked[0].separate_initial && linked[0].target.is_some());
    assert!(!linked[1..].iter().any(|p| p.separate_initial));
    let (text, targets) = render(&labels, "e,c,a");
    assert_eq!(
        text,
        "Equation\u{a0}(5) and\u{a0}claims\u{a0}2.9 and\u{a0}2.11"
    );
    assert_eq!(
        targets,
        vec![
            ("Equation\u{a0}(5)".into(), 6),
            ("claims\u{a0}2.9".into(), 0),
            ("2.11".into(), 2)
        ]
    );
    labels
        .names
        .read("ref-style unsorted uncompressed")
        .unwrap();
    assert_eq!(
        render(&labels, "c,s,a,b").0,
        "Claim\u{a0}2.11, section\u{a0}4, and\u{a0}claims\u{a0}2.9 and\u{a0}2.10"
    );
    assert!(labels.parts("Cref", "a, ,b").is_err());
    assert!(labels.parts("Cref", "a,missing").is_err());
}
