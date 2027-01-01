//! Plan rows against final glyph advances. Index into the original paragraph
//! instead of splitting it into fake paragraphs (which would move anchors).
use super::super::{Glyphs, typeset};
use super::{Entry, Kind, Paragraph, up};
use std::ops::Range;

#[derive(Default)]
pub(in super::super) struct Offset {
    pub inset: f32,
    pub lock: bool,
    pub gap: u32,
}

fn title_at(s: &str) -> Option<usize> {
    let (word, rest) = s.split_once(char::is_whitespace)?;
    if word
        .trim_end_matches('.')
        .split('.')
        .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        || word.starts_with('第') && word.ends_with(['章', '節', '部'])
        || [
            "定義",
            "定理",
            "補題",
            "命題",
            "系",
            "Definition",
            "Theorem",
            "Lemma",
            "Proposition",
        ]
        .iter()
        .any(|k| word.starts_with(k) && word.ends_with(|c: char| c.is_ascii_digit()))
    {
        let rest = rest.trim_start();
        return (!rest.is_empty()).then_some(s.len() - rest.len());
    }
    None
}

fn glyphs(g: &Glyphs, r: &Range<usize>) -> Option<Range<usize>> {
    Some(g.boundary(r.start)?..g.boundary(r.end)?)
}

// Add space only to a separator, so glyphs, selection and link rectangles
// agree. An entry-wide adjustment must never drift into the next entry.
fn apply(g: &mut Glyphs, gaps: &[(usize, u64)], em: impl Fn(usize) -> f64) {
    if gaps.is_empty() {
        return;
    }
    let mut offset = 0;
    let mut next = gaps.iter().copied().peekable();
    for i in 0..g.items.len() {
        if let Some((_, pad)) = next.next_if(|&(at, _)| at == i) {
            offset += pad;
            g.items[i].x_advance += (pad as f64 / em(i)) as f32;
        }
        g.ends[i] += offset;
    }
}

fn footer(
    p: &Paragraph,
    entries: &[Entry],
    g: &Glyphs,
    width: u64,
    unit: u64,
) -> Option<(u64, Vec<(usize, u64)>)> {
    let mut gaps = Vec::new();
    let mut origin = 0;
    let mut shift = 0;
    let mut last = 0;
    for (i, e) in entries.iter().enumerate() {
        let cap = p.text[e.bytes.clone()].trim();
        let r = glyphs(g, &e.bytes)?;
        let used = g.position(r.end) - g.position(r.start);
        let start = g.position(r.start) + shift;
        let x = if up(cap) {
            let center = width.checked_sub(used)? / 2;
            let min = if i == 0 { 0 } else { start.max(last + unit) };
            let max = width.checked_sub(g.position(g.items.len()) - g.position(r.start))?;
            if min > max {
                return None;
            }
            center.clamp(min, max)
        } else if cap.ends_with('→') || i > 0 && i + 1 == entries.len() && !cap.starts_with('←')
        {
            width.checked_sub(used)?
        } else {
            0
        };
        if i == 0 {
            origin = x;
            shift = x;
        } else {
            if x < last + unit || x < start || r.start == 0 {
                return None;
            }
            let space = r.start - 1;
            if !p.text[g.items[space].text_range.clone()].trim().is_empty() {
                return None;
            }
            gaps.push((space, x - start));
            shift += x - start;
        }
        last = x + used;
        if last > width {
            return None;
        }
    }
    Some((origin, gaps))
}

pub(in super::super) fn compose(
    p: &Paragraph,
    g: &mut Glyphs,
    width: u32,
    unit: u64,
    em: impl Fn(usize) -> f64,
    pieces: &[typeset::Piece],
    offsets: &mut Vec<Offset>,
) -> Option<typeset::Paragraph> {
    let list = p.reader.as_ref()?;
    let w = u64::from(width);
    if w < unit * 4 {
        return None;
    }
    let mut layout = typeset::Paragraph {
        lines: vec![],
        squared_slack: 0,
    };
    if list.kind == Kind::Footer
        && let Some((origin, pads)) = footer(p, &list.entries, g, w, unit)
    {
        apply(g, &pads, em);
        layout.lines.push(typeset::Line {
            source: 0..p.byte_len(),
            visible_end: p.byte_len(),
            columns: width,
        });
        offsets.push(Offset {
            inset: origin as f32,
            ..Default::default()
        });
        return Some(layout);
    }
    let mut starts = Vec::new();
    let mut pads = Vec::new();
    let mut columns = [0u64; 10];
    for e in &list.entries {
        let r = glyphs(g, &e.bytes)?;
        if r.is_empty() {
            return None;
        }
        let level = e.level.clamp(0, 9) as usize;
        let title = title_at(&p.text[e.bytes.clone()])
            .and_then(|n| g.boundary(e.bytes.start + n))
            .filter(|&j| j > r.start && j < r.end);
        if let Some(j) = title {
            let natural = g.position(j) - g.position(r.start);
            // All rows at a given depth share a minimum number field.
            columns[level] = columns[level]
                .max(natural)
                .max((level as u64 + 1) * unit)
                .max(u64::from(list.field) * unit / 10);
        }
        starts.push((r, title, level));
    }
    let mut planned = vec![];
    for (n, (e, (r, title, depth))) in list.entries.iter().zip(starts).enumerate() {
        let head = list.kind == Kind::Heading && n == 0;
        let parent = up(p.text[e.bytes.clone()].trim());
        let indent =
            if list.kind == Kind::Footer || parent || head || list.kind == Kind::Menu && depth == 1
            {
                0
            } else {
                (depth as u64).clamp(1, 4) * unit
            };
        let mut left = indent.min(w / 5);
        let mut column = 0;
        let mut pad = 0;
        if let Some(at) = title {
            let natural = g.position(at) - g.position(r.start);
            column = columns[depth].max(natural);
            if column + left + unit * 2 > w {
                left = 0;
                column = natural;
            }
            pad = column - natural;
            if pad > 0 {
                pads.push((at - 1, pad));
            }
        }
        let mut a = r.start;
        let mut start = e.bytes.start;
        let mut first = true;
        let row_start = layout.lines.len();
        while a < r.end {
            let inset = left + if first { 0 } else { column };
            let room = w.checked_sub(inset + if first { pad } else { 0 })?;
            let mut b = r
                .end
                .min(g.ends.partition_point(|&end| end <= g.position(a) + room));
            let minimum = if first { title.unwrap_or(a) } else { a };
            if b <= minimum {
                return None;
            }
            if b < r.end {
                // Prefer the normal Japanese/Latin break opportunities. When
                // a title has no spaces use whole clusters as the last resort.
                let slot = list.kind == Kind::Contents;
                if slot {
                    // The reserved folio and trailing glue are not a title.
                    // Keep a visible title cluster with them on the last row.
                    let mut tail = r.end - 1;
                    while tail > minimum
                        && p.text[g.items[tail - 1].text_range.clone()]
                            .trim()
                            .is_empty()
                    {
                        tail -= 1;
                    }
                    b = b.min(tail.saturating_sub(1));
                }
                if b <= minimum {
                    return None;
                }
                let at = g.items[b - 1].text_range.end;
                let k = pieces.partition_point(|piece| piece.end <= at);
                if k > 0
                    && let Some(c) = g.boundary(pieces[k - 1].end)
                    && c > minimum
                    && c <= b
                {
                    b = c;
                }
                while b > minimum && g.items[b].text_range.start < g.items[b - 1].text_range.end {
                    b -= 1;
                }
                if b <= minimum {
                    return None;
                }
            }
            let end = if b == r.end {
                e.bytes.end
            } else {
                g.items[b].text_range.start
            };
            let used = g.position(b) - g.position(a) + if first { pad } else { 0 };
            let x = if list.kind == Kind::Footer && p.text[e.bytes.clone()].trim().ends_with('→')
            {
                w - used
            } else if list.kind == Kind::Footer && parent {
                (w - used) / 2
            } else {
                inset
            };
            layout.lines.push(typeset::Line {
                source: start..end,
                visible_end: end,
                columns: used as u32,
            });
            planned.push(Offset {
                inset: x as f32,
                lock: !first && layout.lines.len() - row_start <= 4,
                gap: if first
                    && n > 0
                    && (list.kind == Kind::Heading && n == 1
                        || up(p.text[list.entries[n - 1].bytes.clone()].trim())
                        || parent)
                {
                    3_000
                } else {
                    0
                },
            });
            a = b;
            start = end;
            first = false;
        }
    }
    // Keep short menus together. A long directory may break between
    // entries, but never immediately after the heading or the up link.
    if planned.len() <= 8 {
        for row in planned.iter_mut().skip(1) {
            row.lock = true;
        }
    } else if let Some(row) = planned.get_mut(1) {
        row.lock = true
    }
    apply(g, &pads, em);
    *offsets = planned;
    Some(layout)
}
