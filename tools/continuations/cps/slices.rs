//! Frames are in restore order. Private pushes stay in one Vec. On
//! invocation we splice read-only spans into its logical address space.
//! There is no pointer from a saved span back to an invocation.
use super::{Frame, Stats};
use std::{ops::Range, rc::Rc};

#[derive(Clone)]
pub enum Saved {
    Flat(Rc<[Frame]>),
    Registers(Rc<super::execute::Registers>),
    Parts(Rc<[Span]>, usize),
}

impl Saved {
    pub fn len(&self) -> usize {
        match self {
            Self::Flat(frames) => frames.len(),
            Self::Registers(_) => 1,
            Self::Parts(_, len) => *len,
        }
    }

    // Experimental policy only. Prefer sharing when there is room to
    // amortize the span descriptors and the next label has a known
    // potential request. Neither result is a semantic precondition.
    pub fn prefer_views(&self, joins: &[super::lower::Join]) -> bool {
        let (n, top) = match self {
            Self::Flat(frames) => (1, frames.last()),
            Self::Registers(_) => return false,
            Self::Parts(parts, _) => (
                parts.len(),
                parts.last().and_then(|p| p.frames[p.range.clone()].last()),
            ),
        };
        const MIN_FRAMES_PER_SPAN: usize = 3;
        self.len() / MIN_FRAMES_PER_SPAN >= n
            && matches!(top, Some(Frame::Join(label, _)) if joins[*label].single_effect)
    }

    // Apply once when publishing a capture. A surviving slice owns at
    // most twice its live length in backing slots, even after many cuts.
    // Flat arrays are already exact. The active cursor may still share
    // an older allocation until it is exhausted.
    pub fn compact(mut self, stats: &mut Stats) -> Self {
        if let Self::Parts(parts, _) = &mut self {
            for span in Rc::make_mut(parts) {
                let n = span.range.len();
                if span.frames.len() - n > n {
                    span.frames = Rc::from(&span.frames[span.range.clone()]);
                    span.range = 0..n;
                    stats.compacted += n;
                }
            }
        }
        self
    }

    pub fn visit(&self, mut f: impl FnMut(&Rc<[Frame]>, Range<usize>)) {
        match self {
            Self::Flat(fs) => f(fs, 0..fs.len()),
            Self::Registers(bank) => f(&Rc::from([Frame::Registers(bank.clone())]), 0..1),
            Self::Parts(parts, _) => {
                for span in parts.iter() {
                    f(&span.frames, span.range.clone());
                }
            }
        }
    }
}

#[derive(Clone)]
pub struct Span {
    frames: Rc<[Frame]>,
    range: Range<usize>,
}

struct Active {
    base: usize,    // logical address of the first borrowed frame
    private: usize, // number of private frames below this span
    span: Span,
}

#[derive(Default)]
pub struct Views {
    active: Vec<Active>,
    borrowed: usize,
}

impl Views {
    pub fn installed(&self) -> bool {
        !self.active.is_empty()
    }

    pub fn len(&self, private: &[Frame]) -> usize {
        private.len() + self.borrowed
    }

    pub fn install(&mut self, private: &[Frame], saved: &Saved, stats: &mut Stats) {
        saved.visit(|frames, range| {
            if !range.is_empty() {
                let base = self.len(private);
                self.borrowed += range.len();
                stats.spans += 1;
                self.active.push(Active {
                    base,
                    private: private.len(),
                    span: Span {
                        frames: frames.clone(),
                        range,
                    },
                });
            }
        });
    }

    pub fn pop(&mut self, private: &mut Vec<Frame>, stats: &mut Stats) -> Option<Frame> {
        if let Some(top) = self.active.last_mut()
            && top.private == private.len()
        {
            let span = &mut top.span;
            span.range.end -= 1;
            self.borrowed -= 1;
            stats.reads += 1;
            let value = span.frames[span.range.end].clone();
            if span.range.is_empty() {
                self.active.pop();
            }
            return Some(value);
        }
        private.pop()
    }

    // Address calculation for Local. With several active spans, find
    // just the one whose base precedes the logical slot.
    pub fn get<'a>(&'a self, private: &'a [Frame], i: usize) -> &'a Frame {
        self.at(private, i, self.active.partition_point(|v| v.base <= i))
    }

    fn at<'a>(&'a self, private: &'a [Frame], i: usize, count: usize) -> &'a Frame {
        if count == 0 {
            return &private[i];
        }
        let v = &self.active[count - 1];
        let d = i - v.base;
        if d < v.span.range.len() {
            &v.span.frames[v.span.range.start + d]
        } else {
            &private[v.private + (d - v.span.range.len())]
        }
    }

    // Outer scans in pop order. Locate its starting span once and
    // move the cursor back at each seam.
    pub fn find(
        &self,
        private: &[Frame],
        end: usize,
        mut visit: impl FnMut(&Frame) -> bool,
    ) -> Option<usize> {
        if self.active.is_empty() {
            return private[..end].iter().rposition(visit);
        }
        let mut count = self.active.partition_point(|v| v.base < end);
        (0..end).rev().find(|&i| {
            if count > 0 && self.active[count - 1].base > i {
                count -= 1;
            }
            visit(self.at(private, i, count))
        })
    }

    // Re-capture the logical suffix starting at 'start'. Only private
    // frames move. Borrowed frames are re-sliced, even at a partial cut.
    pub fn take(&mut self, private: &mut Vec<Frame>, start: usize, stats: &mut Stats) -> Saved {
        let total = self.len(private);
        let count = total - start;
        if self
            .active
            .last()
            .is_none_or(|v| start >= v.base + v.span.range.len())
        {
            return Saved::Flat(private.split_off(private.len() - count).into());
        }

        let mut parts = Vec::new();
        while self.len(private) > start {
            let remaining = self.len(private) - start;
            let owned = private.len() - self.active.last().map_or(0, |v| v.private);
            if owned > 0 {
                let n = remaining.min(owned);
                parts.push(Span {
                    frames: private.split_off(private.len() - n).into(),
                    range: 0..n,
                });
            } else {
                let v = self.active.last_mut().unwrap();
                let n = remaining.min(v.span.range.len());
                self.borrowed -= n;
                stats.recut += n;
                if n == v.span.range.len() {
                    parts.push(self.active.pop().unwrap().span);
                } else {
                    let end = v.span.range.end;
                    v.span.range.end -= n;
                    parts.push(Span {
                        frames: v.span.frames.clone(),
                        range: end - n..end,
                    });
                }
            }
        }
        parts.reverse();
        Saved::Parts(parts.into(), count)
    }
}
