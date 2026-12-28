//! Each possible start has two suffix costs: after a discretionary
//! hyphen and after any other break. This is enough history to discourage
//! adjacent hyphens without rescanning entire candidate lines.
use super::{EnglishLines, Error, Piece, typeset};
use std::cmp::Reverse;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Choice {
    detached: usize,
    cost: u128,
    lines: usize,
    next: Reverse<usize>,
    divisions: u32,
}

impl EnglishLines {
    fn badness(&self, room: u64, natural: u64, shrink: u64, stretch: u64, last: bool) -> u128 {
        // A centered title distributes the unused measure on *both*
        // sides of every line, including the last. Giving its final line
        // free slack leaves a single orphaned word in many AMS titles.
        if natural <= room && last && !self.centered {
            return 0;
        }
        let delta = u128::from(natural.abs_diff(room));
        let em = u128::from(self.em);
        if !self.justify && natural <= room {
            return 10 * (delta * 10 / em).pow(2);
        }
        // Cubic badness at the usual half-space stretch or one-third
        // shrink. A line can stretch farther in a narrow column. Charge
        // any unfilled margin independently once every space saturates.
        let (flex, scale) = if natural > room {
            (shrink, 1)
        } else {
            (stretch, 2)
        };
        let flex = u128::from(flex);
        let ratio = delta.min(flex) * scale * 100 / flex.max(1);
        let loose = delta.saturating_sub(flex) * 100 / em;
        ratio.pow(3) / 10_000 + loose.pow(2) / 10
    }

    pub(super) fn wrap(
        &self,
        pieces: &[Piece],
        paragraph: usize,
        available: impl Fn(usize) -> u32,
    ) -> Result<typeset::Paragraph, Error> {
        let n = pieces.len();
        let mut best = typeset::reserve(n + 1)?;
        best.resize(n + 1, [None; 2]);
        best[n] = [Some(Choice {
            detached: 0,
            cost: 0,
            lines: 0,
            next: Reverse(n),
            divisions: 0,
        }); 2];
        let start = |i: usize| if i == 0 { 0 } else { pieces[i - 1].end };
        let mut fail = None;
        let mut hard = n;
        for i in (0..n).rev() {
            let room = u64::from(available(i));
            let mut fits = false;
            if pieces[i].hard {
                hard = i + 1;
            }
            // A natural fit through the next mandatory break has zero
            // badness and no discretionary mark. Every alternative has the
            // same suffix there and pays for at least one more line.
            let first = if self.size(pieces, i, hard).0 <= room {
                hard
            } else {
                i + 1
            };
            for j in first..=hard {
                let last = &pieces[j - 1];
                let (natural, shrink, stretch) = self.size(pieces, i, j);
                let dash = self.ends[j - 1].dash.as_ref();
                let min = natural - shrink;
                // The hyphen is present only at this break. It can be
                // wider than the next fragment, so exclude it when pruning.
                if min - self.dash_width(j) > room {
                    break;
                }
                fits |= min <= room;
                let divided = dash.is_some() || self.ends[j - 1].compound;
                if min <= room
                    && let Some(tail) = best[j][usize::from(divided)]
                {
                    let divisions = if divided { tail.divisions + 1 } else { 0 };
                    let cost = u128::from(self.balance.line)
                        + self.badness(room, natural, shrink, stretch, last.hard);
                    for (prev, cell) in best[i].iter_mut().enumerate() {
                        // In the second state one split precedes this
                        // suffix, so at least one slot is already taken.
                        if divided && divisions + prev as u32 > self.division_limit {
                            continue;
                        }
                        let penalty = if !divided {
                            0
                        } else if prev == 0 {
                            self.balance.hyphen
                        } else {
                            self.balance.consecutive
                        };
                        let choice = Choice {
                            detached: tail.detached + usize::from(self.ends[i].keep),
                            cost: tail.cost + cost + u128::from(penalty),
                            lines: tail.lines + 1,
                            next: Reverse(j),
                            divisions,
                        };
                        if cell.is_none_or(|old| choice < old) {
                            *cell = Some(choice);
                        }
                    }
                }
            }
            // A suffix can be impossible solely because of later pieces.
            // Diagnose a start only when none of its own breaks fits.
            if !fits {
                fail = Some(i);
            }
        }
        let Some(first) = best[0][0] else {
            let i = fail.ok_or(typeset::Error::NoPagination)?;
            let (columns, _) = self.minimum(pieces, i, i + 1);
            return Err(typeset::Error::TooWide {
                paragraph,
                source: start(i)..pieces[i].visible,
                columns: columns.try_into().map_err(|_| Error::Overflow)?,
            }
            .into());
        };
        let mut lines = typeset::reserve(first.lines)?;
        let mut i = 0;
        let mut prev = 0;
        while i < n {
            let j = best[i][prev].ok_or(Error::Geometry)?.next.0;
            let last = &pieces[j - 1];
            lines.push(typeset::Line {
                source: start(i)..last.end,
                visible_end: last.visible,
                columns: (last.end_column - pieces[i].start_column)
                    .try_into()
                    .map_err(|_| Error::Overflow)?,
            });
            prev = usize::from(self.ends[j - 1].dash.is_some() || self.ends[j - 1].compound);
            i = j;
        }
        Ok(typeset::Paragraph {
            lines,
            squared_slack: 0,
        })
    }
}
