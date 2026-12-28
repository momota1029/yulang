//! The page commands identify headings before their styled runs arrive.
//! Collect ranges here, while paragraph indices still refer to source order.
use super::Paragraph;
use std::collections::BTreeMap;
pub(crate) mod math;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Settings {
    pub numbered: bool,
    pub depth: i8,
    pub open: i8,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            numbered: false,
            depth: 8,
            open: -1,
        }
    }
}

fn level(s: &str) -> Result<i8, &'static str> {
    s.parse()
        .ok()
        .filter(|n| (-1..=8).contains(n))
        .ok_or("invalid bookmark level")
}

impl Settings {
    pub fn read(spec: &str) -> Result<Self, &'static str> {
        let mut words = spec.split_ascii_whitespace();
        let numbered = match words.next() {
            Some("numbered") => true,
            Some("plain") => false,
            _ => return Err("expected bookmark numbering"),
        };
        let depth = level(words.next().unwrap_or(""))?;
        let open = level(words.next().unwrap_or(""))?;
        if words.next().is_some() {
            return Err("extra bookmark settings");
        }
        Ok(Self {
            numbered,
            depth,
            open,
        })
    }
}

pub(crate) fn entry(spec: &str) -> Result<(i8, &str), &'static str> {
    let (rank, text) = spec.split_once(' ').unwrap_or((spec, ""));
    Ok((level(rank)?, text))
}

#[derive(Default)]
struct Mark {
    level: i8,
    title: Option<String>,
    number: Option<String>,
    range: Option<std::ops::Range<usize>>,
    formulas: Vec<(usize, String)>,
}

impl Mark {
    fn title(self, text: &str, numbered: bool) -> Result<String, &'static str> {
        if let Some(title) = self.title {
            return Ok(title);
        }
        let span = self.range.unwrap_or(0..text.len());
        let mut title = String::new();
        let mut start = span.start;
        for (at, formula) in self.formulas {
            if span.contains(&at) {
                title.push_str(text.get(start..at).ok_or("invalid bookmark position")?);
                title.push_str(&formula);
                start = at;
            }
        }
        title.push_str(text.get(start..span.end).ok_or("invalid bookmark range")?);
        if let Some(number) = self.number {
            // Chapter numbers can be lifted out of the first text run
            // by the page style. Remove only a synthetic separator.
            let text = title
                .strip_prefix(&number)
                .and_then(|s| s.strip_prefix('　').or_else(|| s.strip_prefix(". ")))
                .unwrap_or(&title);
            return Ok(if numbered {
                format!("{number} {text}")
            } else {
                text.to_owned()
            });
        }
        Ok(title)
    }
}

#[derive(Default)]
pub(super) struct Bookmarks {
    pub settings: Settings,
    items: BTreeMap<usize, Mark>,
    run: Option<(usize, usize)>,
}

impl Bookmarks {
    pub fn heading(&mut self, index: usize, spec: &str) -> Result<(), &'static str> {
        let (level, number) = entry(spec)?;
        if level <= self.settings.depth {
            self.items.entry(index).or_insert_with(|| Mark {
                level,
                title: None,
                number: (!number.is_empty()).then(|| number.to_owned()),
                ..Mark::default()
            });
        }
        Ok(())
    }

    pub fn insert(&mut self, index: usize, level: i8, title: &str) {
        self.items.insert(
            index,
            Mark {
                level,
                title: (!title.is_empty()).then(|| title.to_owned()),
                ..Mark::default()
            },
        );
    }

    pub fn start(&mut self, parts: &[Paragraph], spec: &str) -> Result<(), &'static str> {
        let (level, title) = entry(spec)?;
        let last = parts.last().ok_or("bookmark outside paragraph")?;
        let i = parts.len() - 1;
        if self.run.replace((i, last.byte_len())).is_some() {
            return Err("nested inline bookmark");
        }
        self.insert(i, level, title);
        Ok(())
    }

    pub fn end(&mut self, parts: &[Paragraph]) -> Result<(), &'static str> {
        let (i, start) = self
            .run
            .take()
            .filter(|(i, _)| i + 1 == parts.len())
            .ok_or("unmatched inline bookmark")?;
        let mark = self.items.get_mut(&i).ok_or("missing inline bookmark")?;
        mark.range = Some(start..parts[i].byte_len());
        Ok(())
    }

    pub fn whole(&mut self, parts: &[Paragraph]) {
        if let Some(index) = parts.len().checked_sub(1)
            && let Some(mark) = self.items.get_mut(&index)
        {
            mark.range.get_or_insert(0..parts[index].byte_len());
        }
    }

    pub fn formula(&mut self, parts: &[Paragraph], value: &str) -> Result<(), &'static str> {
        if let Some(index) = parts.len().checked_sub(1)
            && let Some(mark) = self.items.get_mut(&index)
            && mark.title.is_none()
        {
            mark.formulas
                .push((parts[index].byte_len(), math::read(value)?));
        }
        Ok(())
    }

    pub fn finish(self, parts: &mut [Paragraph]) -> Result<(), &'static str> {
        if self.run.is_some() {
            return Err("unclosed inline bookmark");
        }
        for (i, mark) in self.items {
            let p = parts.get_mut(i).ok_or("missing bookmarked paragraph")?;
            let level = mark.level;
            let title = mark.title(p.plain_text(), self.settings.numbered)?;
            p.bookmark(
                level,
                Some(title),
                self.settings.open >= 0 && level <= self.settings.open,
            );
        }
        Ok(())
    }
}
