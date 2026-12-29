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
        let mut flags = command.split_ascii_whitespace();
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
                _ => return Err("invalid reference option"),
            }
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
}

impl<'a> Part<'a> {
    fn new(text: String, target: Option<&'a Label<'a>>) -> Self {
        Self {
            text,
            target,
            separate_initial: false,
        }
    }
}

fn consecutive(left: &str, right: &str) -> bool {
    fn split(value: &str) -> Option<(&str, u32)> {
        let (prefix, last) = value.rsplit_once('.').unwrap_or(("", value));
        Some((prefix, last.parse().ok()?))
    }
    matches!((split(left), split(right)), (Some((a,n)),Some((b,m))) if a == b && n.checked_add(1) == Some(m))
}

// English cleveref binds "and" and "to" to the following target.
// Keep the break before the conjunction, outside the linked number.
fn conjunction(index: usize, total: usize, groups: bool) -> &'static str {
    match (index, total) {
        (0, _) => "",
        (_, 2) => " and\u{a0}",
        (i, n) if i + 1 < n => ", ",
        _ if groups => ", and\u{a0}",
        _ => " and\u{a0}",
    }
}

fn ranges(numbers: &[Number<'_>], compress: bool) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < numbers.len() {
        let mut end = i;
        if compress {
            while end + 1 < numbers.len()
                && (numbers[end].1.command == numbers[end + 1].1.command
                    || consecutive(&numbers[end].0, &numbers[end + 1].0))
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
        out.push(Part::new(text, Some(target)));
        return;
    }
    if !prefix.is_empty() {
        out.push(Part::new(prefix, None));
    }
    if parens {
        out.push(Part::new("(".into(), None));
    }
    out.push(Part::new(number.clone(), Some(target)));
    if parens {
        out.push(Part::new(")".into(), None));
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
            if !self.names.unsorted {
                numbers.sort_by_key(|n| n.1.command);
            }
            let spans = ranges(&numbers, !self.names.uncompressed);
            let plural = spans.len() > 1 || spans[0].0 != spans[0].1;
            let (name, separate_initial) = self.names.name(g == 0 && op == "Cref", kind, plural);
            if g != 0 {
                parts.push(Part::new(conjunction(g, count, true).into(), None));
            }
            for (i, &(first, last)) in spans.iter().enumerate() {
                if i != 0 {
                    parts.push(Part::new(conjunction(i, spans.len(), false).into(), None));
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
                    parts.push(Part::new(" to\u{a0}".into(), None));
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
