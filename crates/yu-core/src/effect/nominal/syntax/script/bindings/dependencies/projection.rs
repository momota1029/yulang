//! ReadProjection.indexed_scan. Keep one ordered sequence, even when
//! every enclosing declaration will ask about the same inner body.
use super::*;
use rustc_hash::FxHashMap;
use std::{cell::RefCell, ops::Range};

#[derive(Default)]
pub(in super::super::super) struct Bodies {
    nested: RefCell<FxHashMap<Node, Slice>>,
    lambdas: RefCell<FxHashMap<Node, Rc<[SyntaxToken]>>>,
}

impl Bodies {
    pub(in super::super) fn read(
        &self,
        reads: &mut Reads,
        link: Option<&Link>,
        body: &Node,
        name: &str,
        bound: &dyn Fn(&str) -> bool,
    ) {
        if let Some(slice) = self.nested.borrow().get(body)
            && slice.events.covers(reads)
        {
            slice.replay(reads, name, bound);
            return;
        }
        reads.walk(link, body, name, bound, Some(self));
    }

    pub(in super::super::super) fn get(
        &self,
        link: Option<&Link>,
        node: &Node,
    ) -> Rc<[SyntaxToken]> {
        debug_assert_eq!(node.kind(), K::LambdaExpression);
        self.lambdas
            .borrow_mut()
            .entry(node.clone())
            .or_insert_with(|| {
                let mut reads = Reads::default();
                self.read(&mut reads, link, node, "", &|_| false);
                reads.references.into()
            })
            .clone()
    }
}

struct Slice {
    events: Rc<Events>,
    range: Range<usize>,
    depth: usize,
}

impl Slice {
    fn replay(&self, reads: &mut Reads, name: &str, bound: &dyn Fn(&str) -> bool) {
        self.events
            .select(self.range.clone(), self.depth, |event| match event {
                Event::Token(t, mode) => {
                    if matches!(mode, Mode::Path) || !bound(t.text()) {
                        reads.token(t.clone(), *mode, name);
                    }
                }
                Event::Inline(ty) => {
                    if let Some(types) = &mut reads.inline_types {
                        types.push(ty.clone());
                    }
                }
                Event::Choice(tail) => {
                    if let Some(choices) = &mut reads.case_choices {
                        choices.record(tail);
                    }
                }
            });
    }
}

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Word,
    Path,
    Rule(bool),
}

impl Reads {
    pub(super) fn token(&mut self, t: SyntaxToken, mode: Mode, name: &str) {
        self.qualified |= matches!(mode, Mode::Path | Mode::Rule(true));
        self.recursive |= !matches!(mode, Mode::Path) && t.text() == name;
        self.references.push(t);
    }
}

pub(super) enum Event {
    Token(SyntaxToken, Mode),
    Inline(Node),
    Choice(Node),
}

#[derive(Default)]
struct Events {
    entries: Vec<(usize, Event)>,
    minima: Vec<usize>,
    choices: bool,
    inline: bool,
}

impl Events {
    fn covers(&self, reads: &Reads) -> bool {
        (self.choices || reads.case_choices.is_none())
            && (self.inline || reads.inline_types.is_none())
    }

    // The midpoint of each split is unique. Recursion is logarithmic
    // in the number of events, independent of syntax depth.
    const LEAF: usize = 8;
    fn build(&mut self, range: Range<usize>) -> usize {
        if range.len() <= Self::LEAF {
            return self.entries[range].iter().map(|x| x.0).min().unwrap();
        }
        let mid = range.start + range.len() / 2;
        let least = self.build(range.start..mid).min(self.build(mid..range.end));
        self.minima[mid] = least;
        least
    }

    fn select(&self, range: Range<usize>, depth: usize, mut emit: impl FnMut(&Event)) {
        if range.len() <= Self::LEAF {
            return self.leaf(range, depth, &mut emit);
        }
        self.visit(0..self.entries.len(), &range, depth, &mut emit)
    }

    fn visit(
        &self,
        block: Range<usize>,
        range: &Range<usize>,
        depth: usize,
        emit: &mut impl FnMut(&Event),
    ) {
        if block.len() <= Self::LEAF {
            return self.leaf(
                block.start.max(range.start)..block.end.min(range.end),
                depth,
                emit,
            );
        }
        let mid = block.start + block.len() / 2;
        if self.minima[mid] > depth {
            return;
        }
        if range.start < mid {
            self.visit(block.start..mid, range, depth, emit);
        }
        if range.end > mid {
            self.visit(mid..block.end, range, depth, emit);
        }
    }

    fn leaf(&self, range: Range<usize>, depth: usize, emit: &mut impl FnMut(&Event)) {
        for (threshold, event) in &self.entries[range] {
            if *threshold <= depth {
                emit(event);
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Capture {
    active: Vec<Open>,
    completed: Vec<(Node, usize, Range<usize>)>,
    events: Events,
    defaults: usize,
}

struct Open {
    at: usize,
    root: Node,
    start: usize,
    defaults: usize,
}

impl Capture {
    pub(super) fn enter(&mut self, at: usize, root: Node) {
        self.active.push(Open {
            at,
            root,
            start: self.events.entries.len(),
            defaults: self.defaults,
        });
    }

    pub(super) fn leave(&mut self, at: usize) {
        while self.active.last().is_some_and(|body| body.at >= at) {
            let depth = self.depth();
            let open = self.active.pop().unwrap();
            if open.defaults == self.defaults {
                self.completed
                    .push((open.root, depth, open.start..self.events.entries.len()));
            }
        }
    }

    pub(super) fn depth(&self) -> usize {
        self.active.len()
    }

    // A default runs a separate scan with earlier fields in scope.
    // Do not publish an enclosing slice that omits those occurrences.
    pub(super) fn separate_default(&mut self) {
        self.defaults += 1;
    }

    pub(super) fn record(&mut self, threshold: usize, event: Event) {
        debug_assert!(threshold <= self.depth() && self.depth() != 0);
        self.events.entries.push((threshold, event));
    }

    pub(super) fn finish(mut self, bodies: &Bodies, reads: &Reads) {
        self.leave(0);
        if self.completed.is_empty() {
            return;
        }
        let mut events = self.events;
        events.inline = reads.inline_types.is_some();
        events.choices = reads.case_choices.is_some();
        let n = events.entries.len();
        if n > Events::LEAF {
            events.minima.resize(n, 0);
            events.build(0..n);
        }
        let events = Rc::new(events);
        let mut nested = bodies.nested.borrow_mut();
        for (root, depth, range) in self.completed {
            nested.insert(
                root,
                Slice {
                    events: events.clone(),
                    depth,
                    range,
                },
            );
        }
    }
}

#[cfg(test)]
mod tests;
