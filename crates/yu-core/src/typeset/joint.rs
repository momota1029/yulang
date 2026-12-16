//! Suffix dynamic program corresponding to Yulang.JointLayout.Paper.
//! A state starts before piece i with 'used' occupied rows on this page.
//! Keep a packed trace and only the scores within reach of the current line.
use super::{Document, Error, Layout, Line, Paragraph, Piece, reserve};
use std::{cmp::Reverse, collections::VecDeque};

pub(super) fn solve(pieces: &[Piece], width: u32, height: u32) -> Result<Document, Error> {
    let n = pieces.len();
    let h = height as usize;
    let states = n
        .checked_mul(h)
        .filter(|&x| x <= 8_000_000)
        .ok_or(Error::StateLimit)?;
    let mut trace = reserve(states)?;
    trace.resize(states, 0u32);
    let mut window: VecDeque<Vec<Option<Plan>>> = VecDeque::new();
    let mut order = reserve(h)?;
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
            let mut row = reserve(h)?;
            row.resize(h, None);
            row
        };
        let first = i == 0 || pieces[i - 1].last;
        for j in (i + 1..=end).rev() {
            let last = pieces[j - 1].last;
            let x = if last {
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
            for (used, best) in row.iter_mut().enumerate().take(i + 1) {
                // A line without a preceding neighbour must have a following
                // one, unless it constitutes the entire paragraph.
                let prev = !first && used > 0;
                let single = first && last;
                if (prev || single || !last)
                    && used + 1 < h
                    && let Some(tail) = next.and_then(|r| r[used + 1])
                {
                    tail.cons(j, false, x, 0).offer(best);
                }
                if (prev || single)
                    && let Some(tail) = closed
                {
                    tail.cons(j, true, x, ((h - used - 1) as u128).pow(2))
                        .offer(best);
                }
            }
        }
        // Equal ranks mean identical sequences of line ends, even if
        // the page breaks differ. Only then can we prefer a later break.
        order.clear();
        for (used, plan) in row.iter().enumerate() {
            if let Some(p) = plan {
                order.push(((Reverse(p.next), p.rank), used));
                trace[i * h + used] = 2 * p.next + u32::from(p.close);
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
    recover(pieces, width, h, &trace, best)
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
    h: usize,
    trace: &[u32],
    best: Plan,
) -> Result<Document, Error> {
    let mut pages = Layout {
        lines: reserve(best.pages as usize)?,
        squared_slack: best.vertical,
    };
    let mut paragraphs = reserve(pieces.iter().filter(|p| p.last).count())?;
    let mut lines = Vec::new();
    let (mut i, mut used, mut start, mut cost) = (0, 0, 0, 0);
    while i < pieces.len() {
        let code = trace[i * h + used];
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
            used = 0;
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
