//! Suffix dynamic program corresponding to Yulang.JointLayout.Paper.
//! A state starts before piece i with 'used' occupied rows on this page.
//! WeightedLayout.Sheet also counts the gaps already opened on this page.
//! Keep a packed trace and only the scores within reach of the current line.
use super::{Document, Error, Layout, Line, Paragraph, Piece, Weighted, reserve};
use std::{cmp::Reverse, collections::VecDeque};

pub(super) fn solve(
    pieces: &[Piece],
    width: u32,
    height: u32,
    weighted: Option<Weighted<'_>>,
) -> Result<Document, Error> {
    let n = pieces.len();
    let h = (height as usize).min(n);
    // When all paragraph gaps are fixed at zero, no counter is needed.
    let stride = match weighted {
        Some(w) if w.policy.high != 0 => gap_states(pieces, width, h, w.headings.len())?,
        _ => 1,
    };
    let states = n
        .checked_mul(h)
        .and_then(|v| v.checked_mul(stride))
        .filter(|&x| x <= 8_000_000)
        .ok_or(Error::StateLimit)?;
    let size = h * stride;
    // Each entry charges the page if the next line closes it.
    let mut finish = reserve(size)?;
    for used in 0..h {
        for gaps in 0..stride {
            finish.push(match weighted {
                Some(w) => w
                    .policy
                    .close(w.height, used + 1, gaps)
                    .map(|(_, cost)| (cost, 0)),
                None => Some((0, (height as u128 - used as u128 - 1).pow(2))),
            });
        }
    }
    let mut trace = reserve(states)?;
    trace.resize(states, 0u32);
    let mut window: VecDeque<Vec<Option<Plan>>> = VecDeque::new();
    let mut order = reserve(size)?;
    let mut end = n;
    for i in (0..n).rev() {
        let start = pieces[i].start_column;
        if pieces[i].hard || pieces[i].last {
            end = i + 1;
        }
        while pieces[end - 1].end_column - start > width as u64 {
            end -= 1;
        }
        let keep = end.min(n - 1) - i;
        let mut row = if window.len() > keep {
            let mut row = window.pop_back().unwrap();
            window.truncate(keep);
            row.fill(None);
            row
        } else {
            let mut row = reserve(size)?;
            row.resize(size, None);
            row
        };
        let first = i == 0 || pieces[i - 1].last;
        for j in (i + 1..=end).rev() {
            let last = pieces[j - 1].last;
            let x = if let Some(w) = weighted {
                w.horizontal(width, &pieces[i], &pieces[j - 1])
            } else if last {
                0
            } else {
                (width as u128 - (pieces[j - 1].end_column - start) as u128).pow(2)
            };
            let next = window.get(j - i - 1);
            let closed = if j == n {
                Some(Plan::default())
            } else {
                next.unwrap()[0]
            };
            let step = stride + usize::from(last && stride > 1);
            for (state, best) in row.iter_mut().enumerate().take((i + 1) * stride) {
                let used = state / stride;
                let gaps = state % stride;
                if gaps > used {
                    continue;
                }
                // Without a preceding neighbour only a whole one-line
                // paragraph may finish its fragment here.
                let prev = !first && used > 0;
                let single = first && last;
                if (prev || single || !last)
                    && used + 1 < h
                    && !(last && stride > 1 && gaps + 1 == stride)
                    && let Some(tail) = next.and_then(|r| r[state + step])
                {
                    tail.cons(j, false, x, 0).offer(best);
                }
                if (prev || single)
                    && !pieces[i].heading
                    && let Some(tail) = closed
                    && let Some((charge, y)) = finish[state]
                {
                    tail.cons(j, true, x + charge, y).offer(best);
                }
            }
        }
        // Equal ranks mean identical sequences of line ends, even if
        // the page breaks differ. Only then can we prefer a later break.
        order.clear();
        for (used, plan) in row.iter().enumerate() {
            if let Some(p) = plan {
                order.push(((Reverse(p.next), p.rank), used));
                trace[i * size + used] = 2 * p.next + u32::from(p.close);
            }
        }
        order.sort_unstable();
        let mut rank = 0;
        for (k, &(key, used)) in order.iter().enumerate() {
            if k > 0 && order[k - 1].0 != key {
                rank += 1;
            }
            row[used].as_mut().unwrap().rank = rank;
        }
        window.push_front(row);
    }
    let best = window[0][0].ok_or(Error::NoPagination)?;
    recover(pieces, width, height, stride, &trace, best)
}

// A page with g gaps contains g-1 whole interior paragraphs and at
// least one line at each edge. Bound g using a sliding window over
// minimum paragraph lengths. This also bounds live rows on long texts.
fn gap_states(pieces: &[Piece], width: u32, h: usize, paragraphs: usize) -> Result<usize, Error> {
    if h < 3 || paragraphs < 3 {
        return Ok(h.min(paragraphs));
    }
    let mut lengths = reserve(paragraphs)?;
    let mut start = None;
    let mut count = 0;
    for piece in pieces {
        if start.is_none_or(|s| piece.end_column - s > width as u64) {
            start = Some(piece.start_column);
            count += 1;
        }
        if piece.hard || piece.last {
            start = None;
        }
        if piece.last {
            lengths.push(count);
            count = 0;
        }
    }
    let mut left = 1;
    let mut occupied = 0;
    let mut bound = 2;
    for right in 1..paragraphs - 1 {
        occupied += lengths[right];
        while occupied > h - 2 {
            occupied -= lengths[left];
            left += 1;
        }
        bound = bound.max(right + 3 - left);
    }
    Ok(bound)
}

#[derive(Clone, Copy, Default)]
struct Plan {
    pages: u32,
    lines: u32,
    horizontal: u128,
    vertical: u128,
    next: u32,
    rank: u32,
    close: bool,
}

impl Plan {
    fn cons(self, j: usize, close: bool, x: u128, y: u128) -> Self {
        Self {
            pages: self.pages + u32::from(close),
            lines: self.lines + 1,
            horizontal: self.horizontal + x,
            vertical: self.vertical + y,
            next: j as u32,
            rank: self.rank,
            close,
        }
    }
    fn key(self) -> (u32, u32, u128, u128, Reverse<u32>, u32, bool) {
        (
            self.pages,
            self.lines,
            self.horizontal,
            self.vertical,
            Reverse(self.next),
            self.rank,
            self.close,
        )
    }
    fn offer(self, best: &mut Option<Self>) {
        if best.is_none_or(|b| self.key() < b.key()) {
            *best = Some(self);
        }
    }
}

fn recover(
    pieces: &[Piece],
    width: u32,
    height: u32,
    stride: usize,
    trace: &[u32],
    best: Plan,
) -> Result<Document, Error> {
    let size = (height as usize).min(pieces.len()) * stride;
    let mut gaps = 0;
    let mut pages = Layout {
        lines: reserve(best.pages as usize)?,
        squared_slack: 0,
    };
    let mut paragraphs = reserve(pieces.iter().filter(|p| p.last).count())?;
    let mut lines = Vec::new();
    let (mut i, mut used, mut start, mut cost) = (0, 0, 0, 0);
    while i < pieces.len() {
        let code = trace[i * size + used * stride + gaps];
        let next = (code / 2) as usize;
        let last = &pieces[next - 1];
        let columns = (last.end_column - pieces[i].start_column) as u32;
        lines.push(Line {
            source: start..last.end,
            visible_end: last.visible,
            columns,
        });
        used += 1;
        if code % 2 == 1 {
            pages.lines.push(used as u32);
            pages.squared_slack += (height as u128 - used as u128).pow(2);
            used = 0;
            gaps = 0;
        } else if last.last && stride > 1 {
            gaps += 1;
        }
        if last.last {
            paragraphs.push(Paragraph {
                lines: std::mem::take(&mut lines),
                squared_slack: cost,
            });
            start = 0;
            cost = 0;
        } else {
            cost += ((width - columns) as u128).pow(2);
            start = last.end;
        }
        i = next;
    }
    Ok(Document { paragraphs, pages })
}
