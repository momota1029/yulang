//! Hit testing and physical arrow-key movement on the visible paper.
//! Keep one navigation table per source map and viewport. A caret at a
//! soft wrap needs an edge in addition to its source byte offset.
use crate::{Kind, Site};
use std::{collections::HashMap, ops::Range};

/// Choose the innermost editable site under the pointer.
pub fn hit(sites: &[Site], x: f32, y: f32) -> Option<&Site> {
    hit_index(sites.iter().enumerate(), x, y).map(|index| &sites[index])
}

/// Like [hit], but preserve original indices when filtering pages or files.
pub fn hit_index<'a>(
    sites: impl IntoIterator<Item = (usize, &'a Site)>,
    x: f32,
    y: f32,
) -> Option<usize> {
    sites
        .into_iter()
        .filter(|(_, s)| s.left <= x && x <= s.right && s.top <= y && y <= s.bottom)
        .min_by_key(|(_, s)| s.priority())
        .map(|(index, _)| index)
}

/// A mapped boundary consumes the arrow key. An unmapped position instead
/// lets the host editor handle the key, e.g. in the manuscript preamble.
#[derive(Clone, Copy, Debug, PartialEq, serde::Serialize)]
pub enum Step {
    Boundary,
    Moved {
        index: usize,
        right: bool,
        /// A horizontal step traverses the command at this index. The
        /// editor can offer its spelling instead of skipping the command.
        through: bool,
        /// Preferred horizontal position for the next vertical step.
        aim: Option<f32>,
    },
}

#[derive(Clone, Debug, Default)]
pub struct Navigation {
    files: HashMap<String, usize>,
    rows: Vec<Vec<Cell>>,
}

impl Navigation {
    /// Supply (map index, file, physical page, site) in reading order. Filter
    /// hidden slide steps before calling. Coordinates are page fractions.
    pub fn new<'a>(entries: impl IntoIterator<Item = (usize, &'a str, usize, &'a Site)>) -> Self {
        let mut nav = Self::default();
        let mut previous = None;
        let mut entries = entries.into_iter().peekable();
        while let Some((mut index, mut file, page, mut site)) = entries.next() {
            // An outer command can map to every glyph of a nested literal.
            // Use one physical cell per cluster, just as for pointer hits.
            while let Some((i, name, _, other)) =
                entries.next_if(|(_, _, p, s)| *p == page && site.same_cluster(s))
            {
                if other.priority() < site.priority() {
                    (index, file, site) = (i, name, other);
                }
            }
            let key = (page, site.paragraph, site.row);
            if previous != Some(key) {
                nav.rows.push(Vec::new());
                previous = Some(key);
            }
            let row = nav.rows.last_mut().unwrap();
            let file = match nav.files.get(file) {
                Some(&id) => id,
                None => {
                    let id = nav.files.len();
                    nav.files.insert(file.to_owned(), id);
                    id
                }
            };
            if let Some(last) = row.last_mut()
                && last.file == file
                && last.range == site.range
            {
                // A command can render many glyphs at one source range.
                // Retain the real map indices for both outer edges.
                last.right = site.right;
                last.last = index;
            } else {
                row.push(Cell {
                    file,
                    range: site.range.clone(),
                    first: index,
                    last: index,
                    left: site.left,
                    right: site.right,
                    embedding: site.kind == Kind::Embedding,
                });
            }
        }
        nav
    }

    /// Move from a UTF-8 byte position. Pass the previous (map index, right
    /// edge) as `pin` and the prior vertical target as `aim`. Clear both
    /// after an edit. Unknown keys and unmapped positions return None.
    pub fn step(
        &self,
        file: &str,
        byte: usize,
        key: &str,
        pin: Option<(usize, bool)>,
        aim: Option<f32>,
    ) -> Option<Step> {
        let (forward, vertical) = match key {
            "ArrowRight" => (true, false),
            "ArrowLeft" => (false, false),
            "ArrowDown" => (true, true),
            "ArrowUp" => (false, true),
            _ => return None,
        };
        let file = *self.files.get(file)?;
        let (r, i, right) = self.locate(file, byte, pin)?;
        let row = &self.rows[r];
        let next_row = || adjacent(r, self.rows.len(), forward).map(|r| &self.rows[r]);

        if vertical {
            let Some(next) = next_row() else {
                return Some(Step::Boundary);
            };
            let x = aim
                .filter(|x| x.is_finite())
                .unwrap_or_else(|| row[i].x(right));
            // In a tie the first edge in reading order wins.
            let (cell, right) = next
                .iter()
                .flat_map(|c| [(c, false), (c, true)])
                .min_by(|(a, ar), (b, br)| (a.x(*ar) - x).abs().total_cmp(&(b.x(*br) - x).abs()))?;
            return Some(cell.moved(right, false, Some(x)));
        }

        let target = if right != forward {
            Some(i)
        } else {
            adjacent(i, row.len(), forward)
        };
        if let Some(j) = target {
            return Some(row[j].moved(forward, true, None));
        }
        let Some(next) = next_row() else {
            return Some(Step::Boundary);
        };
        let cell = if forward { next.first()? } else { next.last()? };
        // A soft wrap shares a byte. A paragraph break, discarded space
        // or file change has its own insertion point before the next cell.
        let shared = cell.file == file && cell.byte(!forward) == byte;
        Some(cell.moved(if shared { forward } else { !forward }, shared, None))
    }

    fn locate(
        &self,
        file: usize,
        byte: usize,
        pin: Option<(usize, bool)>,
    ) -> Option<(usize, usize, bool)> {
        let mut first = None;
        let mut edge = None;
        let mut interior = None;
        for (r, row) in self.rows.iter().enumerate() {
            for (i, cell) in row.iter().enumerate() {
                if cell.file != file || byte < cell.range.start || byte > cell.range.end {
                    continue;
                }
                let right = byte == cell.range.end;
                let here = (r, i, right);
                // A generated heading or caption can cover the entire
                // body in source. Prefer either exact edge of an inner
                // cell, even when the outer command appears first.
                if !right && byte != cell.range.start {
                    interior.get_or_insert(here);
                    continue;
                }
                if pin == Some((cell.index(right), right)) {
                    return Some(here);
                }
                if right {
                    edge = Some(here);
                } else if first.is_none() {
                    first = Some(here);
                    if pin.is_none() {
                        return first;
                    }
                }
            }
        }
        first.or(edge).or(interior)
    }
}

fn adjacent(index: usize, len: usize, forward: bool) -> Option<usize> {
    if forward {
        (index + 1 < len).then_some(index + 1)
    } else {
        index.checked_sub(1)
    }
}

#[derive(Clone, Debug)]
struct Cell {
    file: usize,
    range: Range<usize>,
    first: usize,
    last: usize,
    left: f32,
    right: f32,
    embedding: bool,
}

impl Cell {
    fn index(&self, right: bool) -> usize {
        if right { self.last } else { self.first }
    }
    fn x(&self, right: bool) -> f32 {
        if right { self.right } else { self.left }
    }
    fn byte(&self, right: bool) -> usize {
        if right {
            self.range.end
        } else {
            self.range.start
        }
    }
    fn moved(&self, right: bool, through: bool, aim: Option<f32>) -> Step {
        Step::Moved {
            index: self.index(right),
            right,
            through: through && self.embedding,
            aim,
        }
    }
}

#[cfg(test)]
mod tests;
