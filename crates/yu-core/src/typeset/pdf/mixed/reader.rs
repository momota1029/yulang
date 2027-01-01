//! Reading canvas only. Keep source paragraphs and references intact. A reader
//! entry refers to existing byte ranges even when a long title spans lines.
use super::{Alignment, Content, Hyperlink, Paragraph};
use std::collections::BTreeSet;
use std::ops::Range;
mod lines;
pub(super) use lines::compose;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Contents,
    Menu,
    Footer,
    Heading,
}
#[derive(Clone, PartialEq)]
struct Entry {
    bytes: Range<usize>,
    level: i8,
}
#[derive(Clone, PartialEq)]
pub(super) struct List {
    kind: Kind,
    entries: Vec<Entry>,
    field: u16,
}

fn up(s: &str) -> bool {
    s.starts_with('↑') || matches!(s, "目次" | "全体目次" | "Contents" | "Table of contents")
}
fn direction(s: &str) -> bool {
    s.starts_with('←') || s.ends_with('→')
}

fn simple(p: &Paragraph) -> bool {
    p.bottom_at.is_none()
        && p.slide.is_none()
        && p.item.is_none()
        && p.article_list.is_none()
        && p.callouts.is_empty()
        && p.composition.column_width().is_none()
        && p.text_boxes.is_empty()
        && p.glues.is_empty()
        && p.marks.is_none()
        && !p.text.contains('\n')
        && !p.display_math
        && p.runs
            .iter()
            .all(|r| matches!(r.content, Content::Text | Content::Page(_)))
}

fn links(p: &Paragraph) -> Option<Vec<(Range<usize>, usize)>> {
    if p.references.is_empty() || !simple(p) || !p.slots.is_empty() {
        return None;
    }
    let mut at = 0;
    let mut v = Vec::new();
    for (r, t) in &p.references {
        let Hyperlink::Paragraph(id) = t else {
            return None;
        };
        if !p.text.get(at..r.start)?.trim().is_empty() || p.text.get(r.clone())?.trim().is_empty() {
            return None;
        }
        at = r.end;
        v.push((r.clone(), *id));
    }
    p.text[at..].trim().is_empty().then_some(v)
}

fn classify(
    ps: &[Paragraph],
    i: usize,
    parent: Option<usize>,
    math: &BTreeSet<usize>,
) -> Option<List> {
    let p = &ps[i];
    if let Some(id) = p.contents_target {
        if !simple(p)
            || p.references
                .iter()
                .any(|(_, t)| *t != Hyperlink::Paragraph(id))
        {
            return None;
        }
        let level = ps.get(id)?.navigation_level().unwrap_or(1);
        return Some(List {
            kind: Kind::Contents,
            field: 0,
            entries: vec![Entry {
                bytes: 0..p.byte_len(),
                level,
            }],
        });
    }
    if p.navigation_level().is_some() {
        return None;
    }
    let refs = links(p)?;
    let mut entries = Vec::new();
    let mut dirs = 0;
    let mut sub = 0;
    let mut facts = 0;
    let mut count = 0;
    let mut longest = 0;
    let mut study = false;
    let mut back = false;
    for (r, id) in &refs {
        let label = p.text[r.clone()].trim();
        let rank = ps.get(*id)?.navigation_level();
        let parent_link = up(label);
        back |= parent_link;
        let arrow = direction(label);
        dirs += usize::from(arrow);
        if !parent_link && !arrow {
            count += 1;
            facts += usize::from(math.contains(id));
            if let Some(level) = rank {
                if parent
                    .is_none_or(|h| *id > i && ps[h].navigation_level().is_some_and(|l| l < level))
                {
                    sub += 1;
                }
            } else if !math.contains(id) {
                return None;
            }
            longest = longest.max(label.chars().count());
            study |= [
                "手掛かり",
                "ヒント",
                "解答",
                "問題に戻る",
                "Hint ",
                "Answer ",
                "Solution ",
            ]
            .iter()
            .any(|s| label.starts_with(s));
        }
        entries.push(Entry {
            bytes: r.clone(),
            level: if parent_link { 0 } else { rank.unwrap_or(2) },
        });
    }
    // A final "index" or "sources" link can occupy the next slot.
    let terminal = dirs == 1
        && count == 1
        && entries.len() == 3
        && back
        && !study
        && p.text[entries[0].bytes.clone()].starts_with('←')
        && up(p.text[entries[1].bytes.clone()].trim())
        && ps[refs[2].1].navigation_level().is_some();
    if dirs > 0 && (count == 0 || terminal) && entries.len() <= 3 {
        return Some(List {
            kind: Kind::Footer,
            field: 0,
            entries,
        });
    }
    // Heading links at the start of a division, or an explicit directory.
    // Don't turn a short group of study controls into a list of topics.
    let intro = parent.is_none_or(|h| i - h <= 3);
    let directory = parent.is_none()
        && count > 0
        && sub == count
        && (count > 1 || ps.get(i + 1).is_some_and(|p| p.contents_target.is_some()));
    let menu = dirs == 0
        && !study
        && (directory
            || (sub > 0 && sub == count && (back || intro && count >= 2))
            || (count >= 2
                && (count == facts || count == sub + facts)
                && (count >= 3 || longest >= 12)));
    menu.then_some(List {
        kind: Kind::Menu,
        field: 0,
        entries,
    })
}

impl Paragraph {
    /// Last authored byte. Generated child links are view furniture and must
    /// never enter a heading's bookmark, source selection or summary.
    pub fn reader_body(&self) -> &str {
        if let Some(list) = &self.reader
            && list.kind == Kind::Heading
        {
            &self.text[..list.entries[0].bytes.end]
        } else {
            &self.text
        }
    }

    /// Called after numbering, before fallback fonts and the line cache.
    pub fn reader_lists(
        ps: &mut [Self],
        math: &BTreeSet<usize>,
        folded: &BTreeSet<usize>,
        ink: [u8; 3],
        em: f32,
        auto: bool,
    ) {
        let mut path = Vec::<(usize, i8)>::new();
        let mut children = vec![Vec::<usize>::new(); ps.len()];
        let mut blocked = BTreeSet::new();
        for i in 0..ps.len() {
            if let Some(level) = ps[i].navigation_level() {
                while path.last().is_some_and(|(_, l)| *l >= level) {
                    path.pop();
                }
                if let Some(&(parent, _)) = path.last() {
                    children[parent].push(i);
                }
                let title = ps[i].text.trim();
                if folded.contains(&i)
                    || path.last().is_some_and(|(h, _)| blocked.contains(h))
                    || [
                        "解答",
                        "手掛かり",
                        "ヒント",
                        "Answers",
                        "Solutions",
                        "Hints",
                    ]
                    .iter()
                    .any(|s| title.contains(s))
                {
                    blocked.insert(i);
                }
                path.push((i, level));
                ps[i].block.before = ps[i].block.before.max((em * 1.15).round() as u32);
            }
            let parent = path.last().map(|&(h, _)| h);
            ps[i].reader = classify(ps, i, parent, math).map(Box::new);
            let Some(kind) = ps[i].reader.as_ref().map(|s| s.kind) else {
                continue;
            };
            let previous = i
                .checked_sub(1)
                .and_then(|n| ps[n].reader.as_ref())
                .map(|s| s.kind);
            let heading = i > 0 && ps[i - 1].navigation_level().is_some();
            let p = &mut ps[i];
            p.block.indent = 0;
            p.block.align = Alignment::Left;
            if kind == Kind::Contents {
                p.block.before = if previous == Some(Kind::Contents)
                    && p.reader.as_ref().unwrap().entries[0].level <= 1
                {
                    (em * 0.32).round() as u32
                } else {
                    0
                };
            } else if kind == Kind::Menu && previous == Some(Kind::Contents) {
                p.block.before = (em * 0.75).round() as u32;
            } else if kind == Kind::Footer {
                p.block.before = (em * 0.7).round() as u32;
            } else if heading {
                p.block.before = (em * 0.3).round() as u32;
            }
            if i > 0
                && (heading
                    || kind == Kind::Contents
                        && previous != Some(Kind::Contents)
                        && (previous == Some(Kind::Menu)
                            || matches!(
                                ps[i - 1].text.trim(),
                                "目次" | "全体目次" | "Contents" | "Table of contents"
                            )))
            {
                ps[i - 1].keep_next = true;
            }
        }
        // Generated contents use separate paragraphs. Reserve the same
        // number column for 1.9 and 1.10, including a readable separator.
        let mut fields = [0u16; 10];
        for p in ps.iter() {
            if let Some(list) = p.reader.as_deref().filter(|l| l.kind == Kind::Contents) {
                let field = &mut fields[list.entries[0].level.clamp(0, 9) as usize];
                if let Some(number) = p
                    .text
                    .split_whitespace()
                    .next()
                    .filter(|s| s.bytes().all(|c| c.is_ascii_digit() || c == b'.'))
                {
                    let estimate = number
                        .bytes()
                        .take(24)
                        .fold(10, |w, c| w + if c == b'.' { 4 } else { 7 });
                    *field = (*field).max(estimate);
                }
            }
        }
        for p in ps.iter_mut() {
            if let Some(list) = p.reader.as_deref_mut().filter(|l| l.kind == Kind::Contents) {
                list.field = fields[list.entries[0].level.clamp(0, 9) as usize];
            }
        }
        // Only supplement real numbered divisions. Keep the author's choice
        // of entries if a local directory is present, even when incomplete.
        if !auto {
            return;
        }
        for (i, ids) in children.iter().enumerate() {
            if ids.len() < 2
                || blocked.contains(&i)
                || !simple(&ps[i])
                || !ps[i].references.is_empty()
                || !ps[i].slots.is_empty()
                || !matches!(ps[i].navigation_level(), Some(1 | 2))
                || ps[i + 1..ids[0]]
                    .iter()
                    .any(|p| p.reader.is_some() || links(p).is_some())
                || ids.iter().any(|&id| {
                    let t = ps[id].text.trim();
                    blocked.contains(&id)
                        || !t.starts_with(|c: char| c.is_ascii_digit())
                        || t.contains(['\n', '\u{fffc}'])
                })
            {
                continue;
            }
            let mut entries = vec![Entry {
                bytes: 0..ps[i].byte_len(),
                level: 0,
            }];
            for &id in ids {
                let (before, after) = ps.split_at_mut(id);
                let p = &mut before[i];
                let child = &after[0];
                p.set_ink(ink);
                p.styled_text("　", 0, None);
                let start = p.byte_len();
                p.reference(child.text.trim(), 0, None, id);
                entries.push(Entry {
                    bytes: start..p.byte_len(),
                    level: child.navigation_level().unwrap(),
                });
            }
            ps[i].keep_next = false;
            ps[i].keep_whole = false;
            ps[i].reader = Some(Box::new(List {
                kind: Kind::Heading,
                field: 0,
                entries,
            }));
        }
    }
}
