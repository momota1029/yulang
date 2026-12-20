//! Preserve logical slot numbers without rebuilding private append expressions.
//! Only fresh slots may be rewritten by list layout and cast resolution.
use super::*;
use crate::recursive::branch::{BodyCache, Span};
use std::ops::{Index, IndexMut, Range};

#[derive(Default)]
pub(in super::super) struct Cells {
    fresh: Vec<Expr>,
    omitted: usize,
    spans: Vec<Span>,
    // Run and postorder range for fallback, plus the dense prefix length.
    gaps: Vec<(usize, Range<usize>, usize)>,
}

impl Cells {
    pub(in super::super) fn len(&self) -> usize {
        self.fresh.len() + self.omitted
    }

    pub(in super::super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(in super::super) fn push(&mut self, e: Expr) {
        self.fresh.push(e)
    }

    pub(super) fn share(&mut self, previous: usize, len: usize, run: usize, nodes: Range<usize>) {
        if len == 0 {
            return;
        }
        self.spans.push(Span {
            start: self.len(),
            previous,
            len,
        });
        self.gaps.push((run, nodes, self.fresh.len()));
        self.omitted += len;
    }

    pub(in super::super) fn tail(&self, start: usize) -> Option<&[Expr]> {
        if self.spans.last().is_some_and(|s| start < s.start + s.len) {
            return None;
        }
        self.fresh.get(start.checked_sub(self.omitted)?..)
    }

    fn index_of(&self, i: usize) -> Option<usize> {
        let n = self.spans.partition_point(|s| s.start <= i);
        if n == 0 {
            return Some(i);
        }
        let s = &self.spans[n - 1];
        Some(self.gaps[n - 1].2 + i.checked_sub(s.start + s.len)?)
    }

    #[cfg(test)]
    pub(in super::super) fn get(&self, i: usize) -> Option<&Expr> {
        self.fresh.get(self.index_of(i)?)
    }

    pub(in super::super) fn has_spans(&self) -> bool {
        self.omitted > 0
    }

    pub(in super::super) fn link(
        &self,
        (old, next): (&BodyCache, &mut BodyCache),
    ) -> Option<Program> {
        Program::shared(&self.fresh, &self.spans, old, next)
    }

    pub(in super::super) fn expand(self, cache: Option<&Cache>) -> Vec<Expr> {
        if self.spans.is_empty() {
            return self.fresh;
        }
        let mut all = Vec::with_capacity(self.len());
        let runs = &cache.expect("saved sibling ranges").next;
        let mut fresh = self.fresh.into_iter();
        for ((run, range, _), span) in self.gaps.into_iter().zip(self.spans) {
            all.extend(fresh.by_ref().take(span.start - all.len()));
            for frag in &runs[run].code[range] {
                frag.as_ref().expect("closed sibling").expand(&mut all);
            }
            debug_assert_eq!(all.len(), span.start + span.len);
        }
        all.extend(fresh);
        all
    }
}

impl Index<usize> for Cells {
    type Output = Expr;
    fn index(&self, i: usize) -> &Expr {
        &self.fresh[self.index_of(i).expect("mutable builder slot")]
    }
}

impl IndexMut<usize> for Cells {
    fn index_mut(&mut self, i: usize) -> &mut Expr {
        let index = self.index_of(i).expect("mutable builder slot");
        &mut self.fresh[index]
    }
}
