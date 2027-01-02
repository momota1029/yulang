//! Resolve references before building the paragraph index. A template
//! contributes the mark for each ordinal and the text for each work.
//! Reorder text, never rerun an embedding or move its style commands.
#[cfg(any(test, target_arch = "wasm32"))]
pub(super) mod attachment;
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
pub(super) mod index;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::ops::Range;
use std::path::Path;
use yu_core::effect::nominal::syntax::{SourceFile, script::editor::citation};

// The print order only needs first mentions. An editor also needs every
// repeated citation and every work, even one omitted from the printed list.
pub(super) trait Observe {
    fn citation(&mut self, _key: &str, _site: Option<&str>) {}
    fn work(&mut self, _key: &str, _text: &str, _site: Option<&str>) {}
}

impl Observe for () {}

// Sorting applies only after selecting cited works. The document supplies
// the fields in priority order, so PDF and TeX can share collation without
// knowing which bibliography style was used. Equal keys keep first use.
pub(super) fn sort_field(value: &str) -> String {
    use unicode_normalization::{UnicodeNormalization, char::is_combining_mark};
    value
        .nfd()
        .filter(|&c| !is_combining_mark(c) && (c.is_alphanumeric() || c.is_whitespace()))
        .flat_map(char::to_lowercase)
        .collect()
}

#[derive(Debug)]
pub(super) struct Error {
    pub message: String,
    pub missing: Option<String>,
    site: Option<String>,
}

impl Error {
    fn at(site: Option<&str>, message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            missing: None,
            site: site.map(str::to_owned),
        }
    }

    pub fn location<'a>(
        &self,
        entry: &'a Path,
        source: &'a str,
        files: &'a [SourceFile],
    ) -> Option<(&'a Path, &'a str, Range<usize>)> {
        let (_, span, child) = super::origins::site(self.site.as_deref()?, source, files).ok()?;
        let (path, text) = child.map_or((entry, source), |file| (&**file, file.text()));
        let range = self
            .missing
            .as_deref()
            .and_then(|key| literal(text, &span, key))
            .unwrap_or(span);
        Some((path, text, range))
    }
}

// A site may denote arbitrary user code. Narrow only an exact, unescaped
// literal argument carrying the value observed by this rendering.
pub(super) fn literal(text: &str, span: &Range<usize>, key: &str) -> Option<Range<usize>> {
    if let Some(range) = citation::literal(text, span) {
        return (&text[range.clone()] == key).then_some(range);
    }
    // A custom writer can also emit a citation from a quoted argument.
    let expr = text.get(span.clone())?;
    let (head, value) = expr.strip_suffix("\")")?.rsplit_once("(\"")?;
    if !head.starts_with('\\') || value != key || key.contains(['"', '\\', '%']) {
        return None;
    }
    let start = span.start + head.len() + 2;
    Some(start..start + key.len())
}

// A complete entry stays intact until the selected works have been
// sorted. The boundary is in the rendered stream, not the raw .bib
// field: ties, escaped letters and font changes affect its length.
#[derive(Clone, Default)]
pub(super) struct Entry {
    pub text: String,
    credit: Option<(String, usize)>,
}

impl From<String> for Entry {
    fn from(text: String) -> Self {
        Self { text, credit: None }
    }
}

impl Entry {
    pub fn credit(&mut self, authors: &str) -> Result<(), &'static str> {
        if self.credit.is_some() || authors.is_empty() || self.text.is_empty() {
            return Err("invalid bibliography credit");
        }
        self.credit = Some((authors.to_owned(), self.text.len()));
        Ok(())
    }

    pub fn write<'a>(&'a self, out: &mut String, previous: &mut Option<&'a str>, rule: &str) {
        let authors = self.credit.as_ref().map(|(name, _)| name.as_str());
        if let Some((_, end)) = &self.credit
            && authors == *previous
        {
            out.push_str(rule);
            out.push_str(&self.text[*end..]);
        } else {
            out.push_str(&self.text);
        }
        *previous = authors;
    }
}

// Keep premeasured inline runs with their work when citation order
// differs from database order. The single-line record is still needed
// by the editor's index, including for works that will not be printed.
fn take_parts(commands: String) -> Result<(String, BTreeMap<String, Entry>), Error> {
    let mut parts = BTreeMap::new();
    if !commands.contains("work-start ") {
        return Ok((commands, parts));
    }
    let mut plain = String::with_capacity(commands.len());
    // Drawing ids count *all* earlier box definitions, even in an
    // uncited work. Preserve their order and define them before the
    // first record that could receive another work's inline boxes.
    let mut boxes = String::new();
    let mut first = None;
    let mut active: Option<(String, Entry)> = None;
    for line in commands.lines() {
        let op = line.split(' ').next().unwrap_or("");
        if first.is_some()
            && matches!(
                op,
                "blank"
                    | "paint"
                    | "shift"
                    | "pair"
                    | "glyph"
                    | "sized"
                    | "ldots"
                    | "cdots"
                    | "bars"
                    | "brace"
                    | "vstack"
                    | "mtext"
                    | "stroke"
            )
        {
            writeln!(boxes, "{line}").unwrap();
        } else if let Some((key, mut runs)) = active.take() {
            match op {
                "end-work" if !runs.text.is_empty() => {
                    parts.insert(key, runs);
                }
                "work-credit" => {
                    runs.credit(line.strip_prefix("work-credit ").unwrap_or(""))
                        .map_err(|msg| Error::at(None, msg))?;
                    active = Some((key, runs));
                }
                _ if matches!(
                    op,
                    "ink" | "style" | "text" | "inline" | "web-url" | "end-link"
                ) || matches!(line, "article-part italic-correction" | "glue newblock") =>
                {
                    writeln!(runs.text, "{line}").unwrap();
                    active = Some((key, runs));
                }
                _ => return Err(Error::at(None, format!("invalid bibliography part {op:?}"))),
            }
        } else if let Some(record) = line.strip_prefix("work-start ") {
            let (key, _, _) = item(record).map_err(|msg| Error::at(None, msg))?;
            first.get_or_insert(plain.len());
            active = Some((key.to_owned(), Entry::default()));
            writeln!(plain, "work {record}").unwrap();
        } else {
            if op == "work" {
                first.get_or_insert(plain.len());
            }
            writeln!(plain, "{line}").unwrap();
        }
    }
    if active.is_some() {
        return Err(Error::at(None, "unclosed bibliography entry"));
    }
    if let Some(at) = first {
        plain.insert_str(at, &boxes);
    }
    Ok((plain, parts))
}

struct Work<'a> {
    text: &'a str,
    index: usize,
    site: Option<&'a str>,
}

fn item(line: &str) -> Result<(&str, &str, &str), &'static str> {
    let mut fields = line.splitn(3, '\t');
    match (fields.next(), fields.next(), fields.next()) {
        (Some(key), Some(mark), Some(text))
            if !key.is_empty() && !mark.is_empty() && !text.is_empty() =>
        {
            Ok((key, mark, text))
        }
        _ => Err("expected a work key, citation mark and formatted entry"),
    }
}

/// Numeric database entries use the same class heading and hanging
/// label as a handwritten thebibliography. Read only the class command,
/// never a similar string in the text of a cited work.
struct JapaneseList {
    heading: &'static str,
    title: &'static str,
    gap: u32,
}

impl JapaneseList {
    fn read(commands: &str) -> Option<Self> {
        let spec = commands
            .lines()
            .find_map(|s| s.strip_prefix("layout js-v1 class="))?;
        let article = match spec.split_ascii_whitespace().next()? {
            "article" => true,
            "book" | "report" => false,
            _ => return None,
        };
        let value = |name: &str| {
            spec.split_ascii_whitespace()
                .find_map(|s| s.strip_prefix(name))
        };
        let length = |name| {
            value(name)?
                .parse::<f64>()
                .ok()
                .filter(|v| (3.0..=96.0).contains(v))
        };
        // \labelsep = .5zw. Both lengths enter the paragraph in
        // thousandths of a point, as for reference_section in js.yu.
        let gap = (500. * length("zw=")?).round();
        let em = (1000. * length("em=")?).round();
        let english = value("english=") == Some("true");
        Some(Self {
            heading: if article {
                "section-star"
            } else {
                "chapter-star"
            },
            title: if !english {
                "参考文献"
            } else if article {
                "References"
            } else {
                "Bibliography"
            },
            gap: (1000. * gap / em).round() as u32,
        })
    }

    fn digits(mark: &str) -> Option<usize> {
        let text = mark.strip_prefix('[')?.strip_suffix(']')?;
        ((1..=8).contains(&text.len()) && text.bytes().all(|b| b.is_ascii_digit()))
            .then_some(text.len())
    }
}

pub(super) fn resolve(commands: String, observer: &mut impl Observe) -> Result<String, Error> {
    if !commands.lines().any(|s| {
        s == "catalogue"
            || s.starts_with("work ")
            || s.starts_with("work-start ")
            || s.starts_with("citation ")
            || s.starts_with("layout nocite ")
    }) {
        return Ok(commands);
    }
    let (commands, formatted) = take_parts(commands)?;
    let mut works = BTreeMap::new();
    let mut marks = Vec::new();
    let mut sort = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut sites = Vec::new();
    let mut catalogue = false;
    let mut wildcard = None;
    for (line, command) in commands.lines().enumerate() {
        if let Some(site) = command.strip_prefix("enter ") {
            sites.push(site);
        } else if command == "leave" {
            sites.pop();
        } else if command == "catalogue" {
            // Ordinals start at one in each list. Never transfer a work
            // to an unrelated list or silently print two different [1]s.
            if catalogue {
                return Err(Error::at(
                    sites.last().copied(),
                    "multiple bibliography lists are not supported",
                ));
            }
            catalogue = true;
        } else if let Some(spec) = command.strip_prefix("work-order ") {
            let (key, value) = spec
                .split_once('\t')
                .ok_or_else(|| Error::at(sites.last().copied(), "invalid work order"))?;
            sort.insert(key, sort_field(value));
        } else if let Some(spec) = command.strip_prefix("work ") {
            let site = sites.last().copied();
            let (key, mark, text) = item(spec).map_err(|msg| Error::at(site, msg))?;
            marks.push(mark);
            let index = works.len() + 1;
            if let Some(prev) = works.insert(key, Work { text, index, site }) {
                let location = |n: usize, site: Option<&str>| match site {
                    Some(s) => format!("entry {n} at source {s}"),
                    None => format!("entry {n}"),
                };
                return Err(Error::at(
                    site,
                    format!(
                        "duplicate bibliography key {key:?} at {} and {}",
                        location(prev.index, prev.site),
                        location(index, site)
                    ),
                ));
            }
            observer.work(key, text, site);
        } else if let Some(list) = command.strip_prefix("layout nocite ") {
            let site = sites.last().copied();
            for key in list.split(',').map(str::trim) {
                if key == "*" {
                    wildcard.get_or_insert((order.len(), line + 1, site));
                } else if seen.insert(key) {
                    order.push((key, line + 1, site));
                }
            }
        } else if let Some(key) = command.strip_prefix("citation ") {
            // A location belongs to the individual citation, not the work.
            let key = key.split_once('\t').map_or(key, |(key, _)| key);
            let site = sites.last().copied();
            observer.citation(key, site);
            if seen.insert(key) {
                order.push((key, line + 1, site));
            }
        }
    }
    // A wildcard inserts all remaining entries in catalogue order at
    // its source position. Later citations still point to these works.
    if let Some((at, line, site)) = wildcard {
        let mut keys: Vec<_> = works.keys().copied().collect();
        keys.sort_by_key(|key| works[key].index);
        let mut later = order.split_off(at);
        let mut emitted: BTreeSet<_> = order.iter().map(|&(key, _, _)| key).collect();
        for key in keys {
            if emitted.insert(key) {
                order.push((key, line, site));
            }
        }
        later.retain(|&(key, _, _)| emitted.insert(key));
        order.extend(later);
    }
    for &(key, line, site) in &order {
        if !works.contains_key(key) {
            let at = site.map_or_else(|| format!("command {line}"), |s| format!("source {s}"));
            return Err(Error {
                message: format!("unknown bibliography key {key:?} at {at}"),
                missing: Some(key.to_owned()),
                site: site.map(str::to_owned),
            });
        }
    }

    if !sort.is_empty() {
        order.sort_by_key(|&(key, _, _)| sort.get(key));
    }
    let mut out = String::with_capacity(commands.len());
    let ams = super::texts::english_article(&commands) && !order.is_empty();
    let dotted = ams && commands.lines().any(|s| s == "work-style amsplain");
    let bysame = commands
        .lines()
        .find_map(|line| line.strip_prefix("work-bysame "))
        .map(|text| format!("text {text}\n"));
    let japanese = JapaneseList::read(&commands).filter(|_| !order.is_empty() && !ams);
    let label = marks
        .get(order.len().saturating_sub(1))
        .copied()
        .unwrap_or("");
    // amsart changes the list's labels for amsplain, but citations
    // (with or without a locator) still have their square brackets.
    let displayed = |s: &str| format!("{}.", s.trim_start_matches('[').trim_end_matches(']'));
    let mut targets = order.into_iter();
    let mut previous = None;
    for command in commands.lines() {
        if ams && command == "catalogue" {
            out.push_str("article-part references\nparagraph\nbookmark 1\ntext References\n");
        } else if command == "catalogue"
            && let Some(list) = &japanese
        {
            writeln!(
                out,
                "layout {}\nparagraph\nbookmark 1\ntext {}",
                list.heading, list.title
            )
            .unwrap();
        } else if let Some(spec) = command.strip_prefix("work ") {
            if let Some((key, _, _)) = targets.next() {
                let (_, mark, _) = item(spec).map_err(|msg| Error::at(None, msg))?;
                let numeric = japanese.as_ref().and_then(|list| {
                    let widest = JapaneseList::digits(label)?;
                    let digits = JapaneseList::digits(mark)?;
                    (digits <= widest).then_some((widest, digits, list.gap))
                });
                if dotted {
                    writeln!(out, "article-part work {}", displayed(label)).unwrap();
                } else if ams {
                    writeln!(out, "article-part work {label}").unwrap();
                }
                if let Some((widest, digits, _)) = numeric {
                    writeln!(out, "layout bib-entry {widest} {digits}").unwrap();
                }
                // The reference index reads the mark on the line
                // immediately following the work's destination.
                if dotted {
                    writeln!(
                        out,
                        "paragraph\nref-text {mark}\nwork-anchor {key}\nheading {}",
                        displayed(mark)
                    )
                    .unwrap();
                } else {
                    writeln!(out, "paragraph\nwork-anchor {key}\nheading {mark}").unwrap();
                }
                if ams {
                    out.push_str("article-part work-gap\n");
                } else if let Some((_, _, gap)) = numeric {
                    writeln!(out, "glue {gap} 0 0 1 0 0 1").unwrap();
                }
                let fixed_gap = ams || numeric.is_some();
                if let Some(parts) = formatted.get(key) {
                    if !fixed_gap {
                        out.push_str("text  \n");
                    }
                    if dotted {
                        parts.write(
                            &mut out,
                            &mut previous,
                            bysame.as_deref().unwrap_or("article-part bysame\n"),
                        );
                    } else {
                        out.push_str(&parts.text);
                    }
                } else {
                    previous = None;
                    let gap = if fixed_gap { "" } else { " " };
                    writeln!(out, "text {gap}{}", works[key].text).unwrap();
                }
            }
        } else if command != "catalogue"
            && command != "work-style amsplain"
            && !command.starts_with("work-bysame ")
            && !command.starts_with("layout nocite ")
            && !command.starts_with("work-order ")
        {
            writeln!(out, "{command}").unwrap();
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn japanese_database_lists_use_the_cited_width_and_the_class_heading() {
        let layout = "layout js-v1 class=article unit=10 em=10 zw=9.25 english=false\n";
        let mut commands = format!("{layout}layout nocite *\ncatalogue\n");
        for i in 1..=10 {
            writeln!(commands, "work k{i}\t[{i}]\tTitle {i}").unwrap();
        }
        let shown = resolve(commands.clone(), &mut ()).unwrap();
        assert!(
            shown.contains("layout section-star\nparagraph\nbookmark 1\ntext 参考文献\n"),
            "{shown}"
        );
        assert_eq!(shown.matches("layout bib-entry 2 1\n").count(), 9);
        assert_eq!(shown.matches("layout bib-entry 2 2\n").count(), 1);
        assert_eq!(
            shown.matches("glue 463 0 0 1 0 0 1\ntext Title").count(),
            10
        );
        let single = commands.replace("layout nocite *", "citation k9");
        let shown = resolve(
            single.replace("article", "book").replace("false", "true"),
            &mut (),
        )
        .unwrap();
        assert!(shown.contains("layout chapter-star\nparagraph\nbookmark 1\ntext Bibliography\nlayout bib-entry 1 1\nparagraph\nwork-anchor k9\nheading [1]\n"));
        let empty = resolve(commands.replace("layout nocite *\n", ""), &mut ()).unwrap();
        assert_eq!(empty, layout);
    }

    #[test]
    fn sorted_marks_select_only_the_cited_works_and_keep_notes() {
        let shown = resolve(
            concat!(
                "citation z\tp. 3\nlayout nocite a\ncatalogue\n",
                "work-order z\tZimmer\nwork z\t[1]\tLast\n",
                "work-order b\tAardvark\nwork b\t[2]\tUnused\n",
                "work-order a\tÅngström\nwork a\t[3]\tFirst\n"
            )
            .into(),
            &mut (),
        )
        .unwrap();
        assert_eq!(
            shown,
            concat!(
                "citation z\tp. 3\nparagraph\nwork-anchor a\nheading [1]\ntext  First\n",
                "paragraph\nwork-anchor z\nheading [2]\ntext  Last\n"
            )
        );
    }

    #[test]
    fn citation_location_is_part_of_the_mark_only() {
        let result = resolve(
            "citation x\tp. 3\ncitation x\tp. 2\ncatalogue\nwork x\t[1]\tOne\n".into(),
            &mut (),
        )
        .unwrap();
        assert_eq!(result.matches("work-anchor x").count(), 1);
        assert!(result.contains("citation x\tp. 3"));
    }

    #[test]
    fn keep_the_fallback_for_an_assembled_bar_in_a_bibliography_entry() {
        let boxes = concat!(
            "bars 0 1 1000 3642 43 0\n",
            "shift 0 167 -250\n",
            "vstack 1 0 1 1000 3 6 333 2050\n",
        );
        let commands =
            format!("citation a\ncatalogue\nwork-start a\t[1]\tA\n{boxes}inline 2\nend-work\n");
        let s = resolve(commands, &mut ()).unwrap();
        assert!(s.contains(&format!("{boxes}paragraph")));
        assert!(s.contains("work-anchor a\nheading [1]\ntext  \ninline 2\n"));
    }

    #[test]
    fn put_inline_boxes_before_reordered_works_and_keep_uncited_ids() {
        let commands = concat!(
            "citation b\ncitation c\ncatalogue\nwork a\t[1]\tA\n",
            "work-start hidden\t[2]\tHidden\nglyph 0 0\ninline 0\nend-work\n",
            "work-start c\t[3]\tC\nsized 1 9 10\ninline 1\nend-work\n",
            "work-start b\t[4]\tB\npair 0 0 0 1 5 0\ninline 2\nend-work\n",
            "text next paragraph\n",
        );
        let s = resolve(commands.into(), &mut ()).unwrap();
        assert!(s.contains("glyph 0 0\nsized 1 9 10\npair 0 0 0 1 5 0\nparagraph"));
        assert!(s.contains("work-anchor b\nheading [1]\ntext  \ninline 2\n"));
        assert!(s.contains("work-anchor c\nheading [2]\ntext  \ninline 1\ntext next paragraph"));
        assert!(!s.contains("Hidden") && !s.contains("work-start") && !s.contains("end-work"));
        for tail in ["text x\n", "end-work\n", "citation b\nend-work\n"] {
            let broken = format!("catalogue\nwork-start a\t[1]\tA\n{tail}");
            assert!(resolve(broken, &mut ()).is_err(), "{tail}");
        }
    }

    #[test]
    fn nocite_is_invisible_and_preserves_citation_and_database_order() {
        let commands = "citation c\nlayout nocite b,*\ncitation b\ncatalogue\nwork z\t[1]\tZ\nwork b\t[2]\tB\nwork a\t[3]\tA\nwork c\t[4]\tC\n";
        let result = resolve(commands.into(), &mut ()).unwrap();
        assert!(!result.contains("nocite"));
        assert_eq!(result.matches("citation ").count(), 2);
        let keys: Vec<_> = result
            .lines()
            .filter_map(|s| s.strip_prefix("work-anchor "))
            .collect();
        assert_eq!(keys, ["c", "b", "z", "a"]);
        assert!(resolve("layout nocite *,missing\ncatalogue\n".into(), &mut ()).is_err());
    }

    #[test]
    fn encounter_order_matches_list_fold() {
        // Compare the indexed implementation to CitationOrder.collect on
        // every word of length at most six over three distinct keys.
        for len in 0..=6 {
            for mut word in 0..3usize.pow(len) {
                let mut input = String::from("catalogue\n");
                let mut expected = String::new();
                let mut seen = Vec::new();
                for (i, key) in ["γ", "α", "β"].into_iter().enumerate() {
                    writeln!(input, "work {key}\t[{}]\tentry {key}", i + 1).unwrap();
                }
                for _ in 0..len {
                    let key = ["α", "β", "γ"][word % 3];
                    word /= 3;
                    if !seen.contains(&key) {
                        seen.push(key);
                        writeln!(
                            expected,
                            "paragraph\nwork-anchor {key}\nheading [{}]\ntext  entry {key}",
                            seen.len()
                        )
                        .unwrap();
                    }
                    writeln!(input, "citation {key}").unwrap();
                }
                expected.push_str(&input[input.find("citation ").unwrap_or(input.len())..]);
                assert_eq!(resolve(input, &mut ()).unwrap(), expected);
            }
        }
    }

    #[test]
    fn missing_work_points_to_the_first_key_or_its_enclosing_expression() {
        let path = Path::new("main.yu");
        for (expression, target) in [
            (r#"\bib("論文-1")"#, "論文-1"),
            (r"\bib(key)", r"\bib(key)"),
        ] {
            let source = format!("題📚{expression}");
            let start = "題📚".len();
            let commands = format!(
                "enter embed:0:{}\nenter embed:{start}:{}\ncitation 論文-1\nleave\nleave\ncitation 論文-1\n",
                source.len(),
                source.len()
            );
            let err = resolve(commands, &mut ()).unwrap_err();
            let (_, text, range) = err.location(path, &source, &[]).unwrap();
            assert_eq!(&text[range], target);
        }
        for site in ["embed:0:4:9", "embed:1:2", "embed:0:10000"] {
            let commands = format!("enter {site}\ncitation x\nleave\n");
            let err = resolve(commands, &mut ()).unwrap_err();
            assert!(err.location(path, "日本語", &[]).is_none());
        }
    }

    #[test]
    fn duplicated_lists_and_keys_point_at_the_second_registration() {
        for line in ["catalogue", "work x\t[2]\tB"] {
            let commands = format!(
                "enter embed:0:1\ncatalogue\nwork x\t[1]\tA\nleave\nenter embed:2:3\n{line}\nleave\n"
            );
            let err = resolve(commands, &mut ()).unwrap_err();
            assert_eq!(
                err.location(Path::new("main.yu"), "a b", &[]).unwrap().2,
                2..3
            );
        }
    }

    #[test]
    fn unrelated_lists_cannot_exchange_entries() {
        let commands = "catalogue\nwork a\t[1]\tA\ncatalogue\nwork b\t[1]\tB\ncitation b\n";
        assert!(
            resolve(commands.into(), &mut ())
                .unwrap_err()
                .message
                .contains("multiple bibliography")
        );
    }
}
