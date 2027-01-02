//! Index the labels of the completed drawing stream, before breaking lines.
//! Both the counter policy and the exact text belong to the Yulang program.
use std::collections::BTreeMap;
pub(crate) mod names;

// Keep link paint independent of the reference text, destination and
// equation counters. The same checked colours feed both output paths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LinkColors {
    pub link: [u8; 3],
    pub cite: [u8; 3],
    pub url: [u8; 3],
    pub toc: &'static str,
}

impl LinkColors {
    pub fn read(spec: &str) -> Result<Self, &'static str> {
        let mut parts = spec.split_ascii_whitespace();
        let mut next = || {
            let raw = parts.next()?;
            let hex = raw.strip_prefix('#').unwrap_or(raw);
            if hex.len() != 6 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return None;
            }
            let [_, r, g, b] = u32::from_str_radix(hex, 16).ok()?.to_be_bytes();
            Some([r, g, b])
        };
        let link = next().ok_or("invalid link color")?;
        let cite = next().ok_or("invalid citation color")?;
        let url = next().ok_or("invalid URL color")?;
        let toc = match parts.next() {
            Some("all") => "all",
            Some("section") => "section",
            Some("page") => "page",
            Some("none") => "none",
            _ => return Err("invalid contents link option"),
        };
        if parts.next().is_some() {
            return Err("extra link color arguments");
        }
        Ok(Self {
            link,
            cite,
            url,
            toc,
        })
    }
}

#[test]
fn link_colors_accept_only_rgb_and_known_contents_modes() {
    let got = LinkColors::read("#fD3517 00Aa00 00bbee all").unwrap();
    assert_eq!(got.link, [253, 53, 23]);
    assert_eq!(got.cite, [0, 170, 0]);
    assert_eq!(got.url, [0, 187, 238]);
    for bad in [
        "fff 000000 000000 none",
        "000000 000000 000000 extra",
        "000000 000000 000000 page red",
        "000000 gg1122 000000 section",
    ] {
        assert!(LinkColors::read(bad).is_err());
    }
}

pub(crate) struct Label<'a> {
    pub(crate) family: &'a str,
    pub text: &'a str,
    description: &'a str,
    pub(super) claim: bool,
    pub paragraph: usize,
    pub slide_page: Option<usize>,
    pub command: usize,
}

pub(crate) struct Index<'a> {
    pub(super) math: super::math_links::Links,
    folios: std::cell::RefCell<BTreeMap<usize, String>>,
    entries: BTreeMap<&'a str, Label<'a>>,
    works: BTreeMap<&'a str, Label<'a>>,
    pub paragraphs: usize,
    pub colors: Option<LinkColors>,
    pub navigation_style: (u32, bool),
    pub names: names::Names,
}

pub(super) fn equation_tag(command: &str) -> Option<(&str, bool)> {
    command
        .strip_prefix("tag ")
        .map(|label| (label, true))
        .or_else(|| {
            command
                .strip_prefix("plain-tag ")
                .map(|label| (label, false))
        })
}

fn key(pair: &str) -> Result<(&str, &str), String> {
    pair.split_once(' ')
        .filter(|(family, name)| !family.is_empty() && !name.is_empty())
        .ok_or_else(|| "expected a reference family and name".into())
}

impl<'a> Index<'a> {
    pub fn deferred<'b>(
        &'b self,
        evaluator: &'b dyn yu_core::typeset::deferred::Evaluate,
    ) -> yu_core::typeset::pdf::mixed::Deferred<'b> {
        yu_core::typeset::pdf::mixed::Deferred {
            evaluator,
            labels: self,
        }
    }

    pub fn read(commands: &'a str) -> Result<Self, String> {
        let mut entries = BTreeMap::new();
        let mut works = BTreeMap::new();
        let mut colors = None;
        let mut navigation_style = (0x168773, false);
        let mut names = names::Names::default();
        let mut lines = commands.lines().enumerate().peekable();
        let mut description = None;
        let mut claim_paragraph = None;
        let mut count = 0usize;
        let mut slide = None;
        let mut frame_number = 0usize;
        let mut physical = 0usize;
        while let Some((i, command)) = lines.next() {
            let next = lines.peek().map_or("", |&(_, l)| l);
            if let Some(spec) = command.strip_prefix("layout link-colors ") {
                colors = Some(LinkColors::read(spec)?);
            } else if let Some(spec) = command.strip_prefix("layout navigation-style ") {
                let (hex, line) = spec.split_once(' ').ok_or("missing navigation style")?;
                if hex.len() != 6 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return Err("expected six hex digits for hover color".into());
                }
                navigation_style = (
                    u32::from_str_radix(hex, 16).map_err(|_| "bad hover color")?,
                    match line {
                        "on" => true,
                        "off" => false,
                        _ => return Err("invalid underline".into()),
                    },
                );
            } else if let Some(spec) = command.strip_prefix("layout ")
                && (spec.starts_with("ref-name ") || spec.starts_with("ref-style"))
            {
                names.read(spec)?;
            } else if command == "layout claim" {
                claim_paragraph = Some(count);
            } else if command == "slide-start" {
                frame_number += 1;
                physical += 1;
                slide = Some((count, physical));
            } else if command == "slide-pause" {
                physical += 1;
            } else if command == "slide-end" {
                slide = None;
            } else if let Some(pair) = command.strip_prefix("slide-anchor ") {
                let (number, name) = key(pair)?;
                let (paragraph, first) = slide.ok_or("label outside a slide")?;
                if number.parse::<usize>() != Ok(frame_number) {
                    return Err("invalid slide number".into());
                }
                let label = Label {
                    family: "slide",
                    claim: false,
                    slide_page: Some(first),
                    text: number,
                    description: number,
                    paragraph,
                    command: i + 1,
                };
                if entries.insert(name, label).is_some() {
                    return Err(format!("duplicate label {name:?}"));
                }
            } else if let Some(value) = command.strip_prefix("ref-text ") {
                if !next.starts_with("anchor ")
                    && !next.starts_with("parent-anchor ")
                    && !next.starts_with("work-anchor ")
                {
                    return Err("reference text without anchor".into());
                }
                description = Some(value);
            } else if command == "paragraph"
                || command.starts_with("display ")
                || command.starts_with("intertext ")
                || command.starts_with("sketch ")
                || command.starts_with("drawing ")
                || command.starts_with("graphic ")
                || command.starts_with("grid ")
            {
                count += 1;
            } else if let Some(name) = command.strip_prefix("work-anchor ") {
                let printed = next
                    .strip_prefix("heading ")
                    .ok_or("expected citation mark")?;
                let text = description.take().unwrap_or(printed);
                let paragraph = count.checked_sub(1).ok_or("work outside paragraph")?;
                works.insert(
                    name,
                    Label {
                        family: "",
                        claim: false,
                        slide_page: None,
                        description: text,
                        text,
                        paragraph,
                        command: i + 1,
                    },
                );
            } else if let Some(pair) = command
                .strip_prefix("anchor ")
                .or_else(|| command.strip_prefix("parent-anchor "))
            {
                let (family, name) = key(pair)?;
                let (text, paragraph) = if command.starts_with("parent-anchor ") {
                    (
                        next.strip_prefix("parent-tag ")
                            .ok_or("missing parent number")?,
                        count,
                    )
                } else if let Some(text) = next.strip_prefix("end-tag ") {
                    (
                        text,
                        count.checked_sub(1).ok_or("end anchor outside paragraph")?,
                    )
                } else if let Some(text) = next.strip_prefix("heading ") {
                    (
                        text,
                        count.checked_sub(1).ok_or("heading outside paragraph")?,
                    )
                } else if let Some((text, _)) = equation_tag(next) {
                    (text, count)
                } else {
                    return Err(format!("anchor {name:?} has no heading or tag"));
                };
                let label = Label {
                    description: description.take().unwrap_or(text),
                    claim: claim_paragraph == Some(paragraph) && next.starts_with("heading "),
                    // Beamer writes the frame's first page to the aux file
                    // even for equations hidden until a later overlay.
                    // Links to such a label also open the first overlay.
                    slide_page: slide.map(|(_, first)| first),
                    family,
                    text,
                    paragraph: slide
                        .filter(|&(_, first)| first != physical)
                        .map_or(paragraph, |(start, _)| start),
                    command: i + 1,
                };
                if let Some(old) = entries.insert(name, label) {
                    return Err(format!(
                        "duplicate label {name:?} at paragraphs {} and {} (commands {} and {})",
                        old.paragraph + 1,
                        paragraph + 1,
                        old.command,
                        i + 1
                    ));
                }
            } else if equation_tag(command).is_some() && !next.starts_with("display ") {
                return Err(format!("tag without display at command {}", i + 1));
            }
        }
        Ok(Self {
            entries,
            works,
            math: Default::default(),
            folios: Default::default(),
            paragraphs: count,
            colors,
            navigation_style,
            names,
        })
    }

    pub(crate) fn navigation_labels(&self) -> impl Iterator<Item = (&str, &Label<'_>)> {
        self.entries
            .iter()
            .chain(&self.works)
            .map(|(&key, label)| (key, label))
    }

    pub fn work(&self, name: &str) -> Result<&Label<'a>, String> {
        self.works
            .get(name)
            .ok_or_else(|| format!("unknown bibliography key {name:?}"))
    }

    // The template may give the same destination a different short form
    // for an unqualified reference. A typed reference still checks family.
    pub fn link(&self, op: &str, value: &str) -> Result<(String, &Label<'a>), String> {
        let target = match op {
            "prefix-ref" => {
                let (prefix, pair) = value
                    .split_once('\t')
                    .ok_or("expected prefix and reference")?;
                let label = self.lookup(pair)?;
                return Ok((format!("{prefix}{}", label.text), label));
            }
            "citation" => {
                if let Some((key, note)) = value.split_once('\t') {
                    let work = self.work(key)?;
                    if note.is_empty() {
                        let mark = work
                            .text
                            .strip_prefix('[')
                            .and_then(|s| s.strip_suffix(']'))
                            .unwrap_or(work.text);
                        return Ok((format!("[{mark}, "), work));
                    }
                    let text = match work.text.strip_suffix(']') {
                        Some(mark) if mark.starts_with('[') => format!("{mark}, {note}]"),
                        _ => format!("{} ({note})", work.text),
                    };
                    return Ok((text, work));
                }
                self.work(value)?
            }
            "ref" => self.lookup(value)?,
            "named" | "auto-ref" | "number-ref" | "paren-ref" => self.named(value)?,
            _ => return Err("unknown link".into()),
        };
        if matches!(op, "number-ref" | "paren-ref") {
            let text = target.text;
            let number = if target.family == "equation" {
                text.strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(text)
            } else if matches!(target.family, "section" | "chapter" | "part")
                && let Some((number, _)) = text.split_once(". ")
                && number
                    .bytes()
                    .all(|b| b == b'.' || b.is_ascii_alphanumeric())
            {
                // English numbered headings are "1.2. Title". Dots in
                // either the hierarchy or the title are not delimiters.
                number
            } else {
                let brief = text.split_once('　').map_or(text, |(n, _)| n);
                // Keep all of A.2 or 付録B.1. Dropping everything before
                // the first digit makes distinct appendices indistinguishable.
                let suffix = brief.split_ascii_whitespace().next_back().unwrap_or(brief);
                let alpha = suffix.strip_prefix("付録").unwrap_or(suffix);
                let serial = suffix.trim_start_matches(|c: char| c.is_ascii_alphabetic());
                if target.family.starts_with("texdoc-")
                    && !serial.is_empty()
                    && serial.bytes().all(|b| b.is_ascii_digit())
                {
                    suffix
                } else if alpha.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
                    && alpha
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'.')
                {
                    suffix
                } else {
                    let digits = brief.trim_start_matches(|ch: char| !ch.is_ascii_digit());
                    if digits.is_empty() { brief } else { digits }
                }
            };
            return Ok((
                if op == "paren-ref" {
                    format!("({number})")
                } else {
                    number.to_owned()
                },
                target,
            ));
        }
        let text = if op == "auto-ref" {
            target.description
        } else {
            target.text
        };
        Ok((text.to_owned(), target))
    }

    pub(crate) fn math_samples(&self) -> String {
        let slots = self.folios.borrow();
        if slots.is_empty() {
            return String::new();
        }
        let mut out = String::new();
        for (&key, label) in &self.entries {
            if let Some(sample) = slots.get(&label.paragraph)
                && !key.contains(char::is_whitespace)
                && out.len() + key.len() + sample.len() < 1 << 20
            {
                out.push_str(key);
                out.push('\t');
                out.push_str(sample);
                out.push('\n');
            }
        }
        out
    }

    pub fn named(&self, name: &str) -> Result<&Label<'a>, String> {
        self.entries
            .get(name)
            .ok_or_else(|| format!("unknown label {name:?}"))
    }

    pub fn lookup(&self, pair: &str) -> Result<&Label<'a>, String> {
        let (family, name) = key(pair)?;
        let target = self.named(name)?;
        if family != target.family {
            return Err(format!(
                "label {name:?} belongs to {}, expected {family}",
                target.family
            ));
        }
        Ok(target)
    }
}

impl yu_core::typeset::pdf::mixed::Labels for Index<'_> {
    fn math_folio(&self, paragraph: usize, label: &str) {
        // Decimal digits have identical advances. A change from 11
        // to 12 needs no second pass and the drawing remains reusable.
        if label.is_empty() || label.len() > 24 {
            return;
        }
        let sample = if label.bytes().all(|b| b.is_ascii_digit()) {
            if label.len() == 1 {
                return;
            }
            "8".repeat(label.len())
        } else if label.bytes().all(|b| b"ivxlcdmIVXLCDM".contains(&b)) {
            label.to_owned()
        } else {
            return;
        };
        self.folios.borrow_mut().insert(paragraph, sample);
    }

    fn object_links(&self, id: usize) -> Vec<yu_core::typeset::pdf::mixed::ObjectLink> {
        self.math.placed(id)
    }

    fn visit_labels(&self, visit: &mut dyn FnMut(&str, &str, usize)) {
        for (&name, label) in &self.entries {
            if label.family != "slide" {
                visit(name, label.text, label.paragraph);
            }
        }
    }

    fn lookup_label(&self, name: &str) -> Result<(&str, usize), String> {
        let label = self.named(name)?;
        Ok((label.description, label.paragraph))
    }
}

pub(crate) fn bottom(spec: &str) -> Result<(u32, &str, &str), &'static str> {
    let mut fields = spec.splitn(3, ' ');
    let size = fields
        .next()
        .and_then(|s| s.parse::<u32>().ok())
        .filter(|n| *n > 0)
        .ok_or("expected positive bottom text size")?;
    let mark = fields
        .next()
        .filter(|s| !s.is_empty())
        .ok_or("missing marker")?;
    let text = fields
        .next()
        .filter(|s| !s.is_empty())
        .ok_or("missing bottom text")?;
    Ok((size, mark, text))
}

#[test]
fn english_sections_offer_short_and_descriptive_links() {
    let labels = Index::read(
        "paragraph\nref-text Section A.3\nanchor section here\nheading A.3. Cases 1. and 2.\n",
    )
    .unwrap();
    assert_eq!(labels.link("number-ref", "here").unwrap().0, "A.3");
    assert_eq!(labels.link("paren-ref", "here").unwrap().0, "(A.3)");
    assert_eq!(labels.link("auto-ref", "here").unwrap().0, "Section A.3");
}

#[test]
fn equation_page_matches_beamer_even_after_a_pause() {
    let commands = "slide-start\nslide-anchor 1 a\nparagraph\nslide-pause\nanchor equation b\ntag 1\ndisplay x\nslide-end";
    let index = Index::read(commands).unwrap();
    assert_eq!(index.named("a").unwrap().slide_page, Some(1));
    let equation = index.named("b").unwrap();
    assert_eq!(
        (equation.paragraph, equation.text, equation.slide_page),
        (0, "1", Some(1))
    );
}

#[test]
fn frame_number_and_first_visible_page_are_independent() {
    let commands = "slide-start\nparagraph\nslide-title-end\nslide-anchor 1 a\nparagraph\nslide-pause\nparagraph\nslide-end\nslide-start\nslide-title-end\nslide-anchor 2 b\nparagraph\nslide-end";
    let index = Index::read(commands).unwrap();
    let first = index.named("a").unwrap();
    let later = index.named("b").unwrap();
    assert_eq!(
        (first.paragraph, first.text, first.slide_page),
        (0, "1", Some(1))
    );
    assert_eq!(
        (later.paragraph, later.text, later.slide_page),
        (3, "2", Some(3))
    );
    assert!(Index::read("slide-anchor 1 a").is_err());
    assert!(Index::read("slide-start\nslide-anchor 1 a\nslide-anchor 1 a\nslide-end").is_err());
}
