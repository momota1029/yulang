mod panels;

use crate::{Kind, Op, Page, Projection, Rect, Site};
use panels::Panels;
use std::ops::Range;
use unicode_segmentation::UnicodeSegmentation;

/// Reflow an edit immediately using estimated widths for inserted graphemes.
/// See [project_with] for the input contract and fallback behavior.
pub fn project(
    page: &Page<'_>,
    source: String,
    head: usize,
    reveal: Option<Range<usize>>,
) -> Option<Projection> {
    project_with(page, source, head, reveal, |_| None)
}

/// Approximate the active paragraph on the last accepted page. Both `head`
/// and the optional range of an expanded command refer to UTF-8 byte offsets
/// in the new source. Return None for invalid boundaries, an unchanged page or
/// an edit requiring full layout. Keep the last good view in those cases.
///
/// Each inserted grapheme can use a measured advance in em. None falls back
/// to 0.57 em for ASCII and 1 em otherwise. Existing clusters retain their
/// original advances. The compositor resolves final breaks and pagination.
pub fn project_with(
    page: &Page<'_>,
    source: String,
    head: usize,
    reveal: Option<Range<usize>>,
    mut measure_em: impl FnMut(&str) -> Option<f32>,
) -> Option<Projection> {
    let area = page.area;
    let old = page.source;
    if !source.is_char_boundary(head)
        || page.final_step < page.index
        || ![
            page.width_pt,
            page.height_pt,
            area.em,
            area.width,
            area.bottom,
            area.leading,
        ]
        .into_iter()
        .all(|n| n.is_finite() && n > 0.)
        || ![area.left[page.index % 2], area.gutter]
            .into_iter()
            .all(f32::is_finite)
        || page.sites.iter().any(|s| {
            s.range.is_empty()
                || old.get(s.range.clone()).is_none()
                || ![s.left, s.right, s.top, s.bottom]
                    .into_iter()
                    .all(f32::is_finite)
                || s.bottom < s.top
                || s.right < s.left
        })
    {
        return None;
    }
    let (mut removed, mut inserted) = difference(old, &source, head)?;
    let spelling = reveal.is_some();
    let mut display = false;
    // A fast typist can edit before the first expanded frame arrives.
    // Replace that entire box with its source in this case.
    if let Some(range) = &reveal {
        let new = source.get(range.clone())?;
        if range.start > inserted.start || range.end < inserted.end {
            return None;
        }
        let former = range.start..old.len().checked_sub(source.len() - range.end)?;
        // The map has no glyph for a hard line break. Rebuild all the
        // lines of a display from source, including the two delimiters.
        display = old.get(former.clone())?.starts_with("$$") || new.starts_with("$$");
        if display
            || !page
                .sites
                .iter()
                .any(|s| s.kind == Kind::Spelling && s.range.start == range.start)
        {
            removed = former;
            inserted = range.clone();
        }
    }
    let anchor = page
        .sites
        .iter()
        .filter(|s| s.range.start <= removed.start && s.range.end >= removed.start)
        .min_by_key(|s| {
            (
                s.kind == Kind::Embedding,
                s.range.start != removed.start,
                s.range.len(),
            )
        })?;
    let paragraph = anchor.paragraph;
    let panels = Panels::on(page, area, paragraph)?;
    let body = area.left[page.index % 2] / page.width_pt;
    let width = area.width / page.width_pt;
    let column = area.columns_at.is_some_and(|i| paragraph >= i) && !area.wide.contains(&paragraph);
    let gutter = area.gutter / page.width_pt;
    let measure = if column {
        (width - gutter) * 0.5
    } else {
        width
    };
    let left = if column && anchor.left >= body + width * 0.5 {
        body + measure + gutter
    } else {
        body
    };
    let right = left + measure;
    let leading = area.leading / page.height_pt;
    let bottom = (area.bottom / page.height_pt).min(1.);
    if !(leading > 0. && measure > 0.)
        || ![leading, measure, left, right, area.em / page.height_pt]
            .into_iter()
            .all(f32::is_finite)
    {
        return None;
    }

    // The first origin at a cluster is the innermost one. Never redraw
    // enclosing command sites on top of their own argument's literal.
    let in_column = |s: &Site| {
        let x = (s.left + s.right) * 0.5;
        x >= left - 0.001 && x <= right + 0.001
    };
    let mut original: Vec<_> = page
        .sites
        .iter()
        .filter(|s| s.paragraph == paragraph && in_column(s))
        .collect();
    original.dedup_by(|a, b| {
        if !a.same_cluster(b) {
            return false;
        }
        // A glyph can belong to both a slide command and a nested literal.
        if a.priority() < b.priority() {
            *b = *a;
        }
        true
    });
    let first = *original.first()?;
    let last = *original.last()?;
    let top = first.top;
    let stop = last.bottom;
    if stop > bottom + 0.003 || first.range.start > removed.start || last.range.end < removed.end {
        return None;
    }
    // Do not crop a ligature at an interior byte boundary.
    for s in &original {
        if s.range.start < removed.start && removed.start < s.range.end {
            inserted.start = s.range.start;
            removed.start = s.range.start;
        }
        if s.range.start < removed.end && removed.end < s.range.end {
            inserted.end = inserted.end.checked_add(s.range.end - removed.end)?;
            removed.end = s.range.end;
        }
    }
    let added = source.get(inserted.clone())?;
    let rebase = |range: &Range<usize>| {
        if range.end <= removed.start {
            Some(range.clone())
        } else if range.start >= removed.end {
            Some(
                inserted.end + (range.start - removed.end)
                    ..inserted.end + (range.end - removed.end),
            )
        } else {
            None
        }
    };
    let text_em = area.em / page.height_pt;
    let mut row = Row {
        panels: &panels,
        bottom,
        x: if display { left } else { first.left },
        y: top,
        left,
        right,
        leading,
        em: text_em,
        index: first.row,
        paragraph,
        ops: vec![],
        sites: vec![],
    };
    for s in original
        .iter()
        .copied()
        .filter(|s| s.range.end <= removed.start)
    {
        row.copy(s, s.range.clone())?;
    }
    for (i, g) in added.grapheme_indices(true) {
        if row.y >= bottom {
            break;
        }
        if matches!(g, "\n" | "\r" | "\r\n") {
            row.next()?;
        } else {
            let start = inserted.start + i;
            let advance = measure_em(g)
                .filter(|n| n.is_finite() && *n >= 0.)
                .unwrap_or(if g.is_ascii() { 0.57 } else { 1. });
            let kind = if spelling {
                Kind::Spelling
            } else {
                Kind::Literal
            };
            row.text(
                g,
                start..start + g.len(),
                kind,
                advance * area.em / page.width_pt,
            )?;
        }
    }
    for s in original
        .iter()
        .copied()
        .filter(|s| s.range.start >= removed.end)
    {
        if row.y >= bottom {
            break;
        }
        row.copy(s, rebase(&s.range)?)?;
    }
    if display {
        row.center_display()?;
    }
    let shift = if panels.is_empty() {
        (row.index as f32 - last.row as f32) * leading
    } else {
        // A full-width obstacle can advance a line by a non-integral step.
        row.y - last.top
    };
    // A single translated texture carries every later line and illustration
    // in this column. Keep the margin, header and folio fixed. At a full-width
    // panel both columns move together; never cut the panel down its middle.
    let split = if column {
        page.sites
            .iter()
            .filter(|s| s.top > stop && area.wide.contains(&s.paragraph))
            .map(|s| s.top)
            .fold(bottom, f32::min)
    } else {
        bottom
    };
    let mut ops = vec![Op::Clear(Rect {
        left,
        top,
        right,
        bottom: split,
    })];
    if split < bottom {
        ops.push(Op::Clear(Rect {
            left: body,
            top: split,
            right: body + width,
            bottom,
        }));
    }
    let mut move_below = |left, right, from: f32, to: f32| {
        let end = to.min(bottom - shift);
        if end > from {
            ops.push(Op::Copy {
                from: Rect {
                    left,
                    right,
                    top: from,
                    bottom: end,
                },
                left,
                top: from + shift,
            });
        }
    };
    move_below(left, right, stop, split);
    if split < bottom {
        move_below(body, body + width, split, bottom);
    }
    panels.protect(&mut ops);
    ops.append(&mut row.ops);
    // Insert the recomposed rows where the original paragraph began.
    // Navigation in other paragraphs keeps the engine's reading order.
    let mut sites = Vec::with_capacity(page.sites.len() - original.len() + row.sites.len());
    for s in page.sites {
        if s.paragraph == paragraph && in_column(s) {
            sites.append(&mut row.sites);
            continue;
        }
        let Some(range) = rebase(&s.range) else {
            continue;
        };
        let fixed = panels.owns(s.paragraph);
        let dy = if !fixed && s.top >= stop && (in_column(s) || s.top >= split) {
            shift
        } else {
            0.
        };
        if !fixed && s.top + dy >= bottom {
            continue;
        }
        if dy != 0.
            && panels.intersects(Rect {
                left: s.left,
                right: s.right,
                top: s.top + dy,
                bottom: s.bottom + dy,
            })
        {
            // A later paragraph would need a second independent rebreak.
            return None;
        }
        sites.push(Site {
            range,
            top: s.top + dy,
            bottom: s.bottom + dy,
            ..s.clone()
        });
    }
    Some(Projection {
        removed,
        inserted,
        source,
        sites,
        ops,
        shift,
    })
}

/// Removed and inserted UTF-8 ranges, aligned to scalar boundaries. Anchor
/// repeated runs to the current caret even when undo shortens the source.
fn difference(a: &str, b: &str, head: usize) -> Option<(Range<usize>, Range<usize>)> {
    if a == b {
        return None;
    }
    let mut start = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
    if head < start && a[head..].ends_with(&b[head..]) {
        start = head;
    }
    while !a.is_char_boundary(start) || !b.is_char_boundary(start) {
        start -= 1;
    }
    let mut suffix = a[start..]
        .bytes()
        .rev()
        .zip(b[start..].bytes().rev())
        .take_while(|(x, y)| x == y)
        .count();
    while !a.is_char_boundary(a.len() - suffix) || !b.is_char_boundary(b.len() - suffix) {
        suffix -= 1;
    }
    Some((start..a.len() - suffix, start..b.len() - suffix))
}

struct Row<'a> {
    panels: &'a Panels,
    bottom: f32,
    x: f32,
    y: f32,
    left: f32,
    right: f32,
    leading: f32,
    em: f32,
    index: usize,
    paragraph: usize,
    ops: Vec<Op>,
    sites: Vec<Site>,
}

impl Row<'_> {
    // All graphemes of one display row form a single text operation.
    // Move the caret stops with the ink, using the actual column opening.
    fn center_display(&mut self) -> Option<()> {
        let mut lines = self.sites.chunk_by_mut(|a, b| a.row == b.row);
        for op in &mut self.ops {
            let Op::Text { rect, .. } = op else {
                return None;
            };
            let line = lines.next()?;
            let (left, right, _) = self.panels.band(Rect {
                left: self.left,
                right: self.right,
                ..*rect
            });
            let dx = (left + right - rect.left - rect.right) * 0.5;
            if rect.left + dx < left - 0.0001 {
                return None;
            }
            rect.left += dx;
            rect.right += dx;
            for site in line {
                site.left += dx;
                site.right += dx;
            }
        }
        lines.next().is_none().then_some(())
    }

    fn next(&mut self) -> Option<()> {
        self.index = self.index.checked_add(1)?;
        self.y += self.leading;
        self.x = self.left;
        Some(())
    }
    fn place(&mut self, width: f32, height: f32, range: Range<usize>, kind: Kind) -> Option<Rect> {
        if self.panels.is_empty() {
            if self.x > self.left && self.x + width > self.right + 0.0001 {
                self.next()?;
            }
        } else {
            loop {
                if self.y + height > self.bottom + f32::EPSILON {
                    return None;
                }
                let (left, right, below) = self.panels.band(Rect {
                    left: self.left,
                    right: self.right,
                    top: self.y,
                    bottom: self.y + height.max(self.em),
                });
                let start = self.x.max(left);
                if start + width <= right + f32::EPSILON {
                    self.x = start;
                    break;
                }
                if self.x > self.left {
                    self.next()?;
                } else {
                    self.y = below?;
                    self.index = self.index.checked_add(1)?;
                }
            }
        }
        let rect = Rect {
            left: self.x,
            right: self.x + width,
            top: self.y,
            bottom: self.y + height,
        };
        if !rect.right.is_finite() || !rect.bottom.is_finite() {
            return None;
        }
        self.sites.push(Site {
            range,
            kind,
            paragraph: self.paragraph,
            row: self.index,
            left: rect.left,
            right: rect.right,
            top: rect.top,
            bottom: rect.bottom,
        });
        self.x += width;
        Some(rect)
    }
    fn copy(&mut self, s: &Site, range: Range<usize>) -> Option<()> {
        let to = self.place((s.right - s.left).max(0.), s.bottom - s.top, range, s.kind)?;
        if let Some(Op::Copy { from, left, top }) = self.ops.last_mut() {
            if *top == to.top
                && from.top == s.top
                && from.bottom == s.bottom
                && from.right == s.left
                && (*left + from.right - from.left - to.left).abs() < 0.00001
            {
                from.right = s.right;
                return Some(());
            }
        }
        self.ops.push(Op::Copy {
            from: Rect {
                left: s.left,
                right: s.right,
                top: s.top,
                bottom: s.bottom,
            },
            left: to.left,
            top: to.top,
        });
        Some(())
    }
    fn text(&mut self, g: &str, range: Range<usize>, kind: Kind, advance: f32) -> Option<()> {
        let next = self.place(advance, self.em, range, kind)?;
        if let Some(Op::Text { rect, text }) = self.ops.last_mut() {
            if rect.top == next.top && rect.right == next.left {
                rect.right = next.right;
                text.push_str(g);
                return Some(());
            }
        }
        self.ops.push(Op::Text {
            rect: next,
            text: g.to_owned(),
        });
        Some(())
    }
}

#[cfg(test)]
mod tests;
