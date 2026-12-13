//! Number a reachable definition once per distinct saved continuation.
//! Resolve the outer handler chain only after joining all framed exits.
use super::{
    Action, Cause, Diagnostic, Draft, Graph, Instr, Node, Pending, Source, Summary, error,
    frames::{Stacks, literal},
    graph::zero_test,
    unsupported,
};
use std::collections::HashMap;

pub(super) enum Body<'a> {
    Branch(&'a Draft, Box<Self>, Box<Self>),
    Jump(usize, &'a Draft),
    Leaf(Action),
}

pub(super) struct Plan<'a> {
    pub bodies: Vec<(usize, Body<'a>)>,
    pub summary: Summary,
}

#[derive(Default)]
struct Work {
    queue: Vec<(usize, usize)>,
    ids: HashMap<(usize, usize), usize>,
    stacks: Stacks,
    summary: Summary,
}

pub(super) fn scan<'a>(
    root: usize,
    source: &'a [Source],
    graph: &Graph,
    sites: &[Node],
) -> Result<Plan<'a>, Diagnostic> {
    let mut work = Work::default();
    work.enqueue(root, 0);
    let mut bodies = vec![];
    while bodies.len() < work.queue.len() {
        let (i, saved) = work.queue[bodies.len()];
        let mut caller = Caller {
            work: &mut work,
            graph,
            source: i,
            saved,
            site: &sites[i],
        };
        let body = caller.prepare(&source[i].body, saved)?;
        bodies.push((i, body));
    }
    Ok(Plan {
        bodies,
        summary: work.summary,
    })
}

impl Work {
    fn enqueue(&mut self, i: usize, stack: usize) -> usize {
        *self.ids.entry((i, stack)).or_insert_with(|| {
            self.queue.push((i, stack));
            self.queue.len() - 1
        })
    }
}

struct Caller<'a> {
    work: &'a mut Work,
    graph: &'a Graph,
    source: usize,
    saved: usize,
    site: &'a Node,
}

impl Caller<'_> {
    fn prepare<'a>(&mut self, e: &'a Draft, stack: usize) -> Result<Body<'a>, Diagnostic> {
        if let Some(x) = zero_test(e) {
            let next = self.work.stacks.zero(stack);
            return self.prepare(x, next);
        }
        let action = match e {
            Draft::Branch(c, a, b) if self.graph.pending(c) => {
                let next = self.work.stacks.cases(a, b, stack, self.site)?;
                return self.prepare(c, next);
            }
            Draft::Branch(c, a, b) => {
                return Ok(Body::Branch(
                    c,
                    Box::new(self.prepare(a, stack)?),
                    Box::new(self.prepare(b, stack)?),
                ));
            }
            Draft::Call(i, a) if self.graph.open(*i) => {
                if stack != self.saved && self.graph.recursive(self.source, *i) {
                    return Err(unsupported(self.site));
                }
                return Ok(Body::Jump(self.work.enqueue(*i, stack), a));
            }
            Draft::Action(x) => match x.as_ref() {
                Pending::Local(a, _) => self.work.stacks.apply(a, stack, self.site)?,
                Pending::Sequence { first, rest } => {
                    let next = self.work.stacks.sequence(rest, stack);
                    return self.prepare(first, next);
                }
                Pending::Consumer { .. } => return Err(unsupported(self.site)),
            },
            Draft::Literal(v) => {
                let val = literal(v).ok_or_else(|| unsupported(self.site))?;
                let a = Action::new(Instr::Lit(val), &|_, _| false)
                    .map_err(|_| error(self.site, Cause::InvalidHandler))?;
                self.work.stacks.apply(&a, stack, self.site)?
            }
            _ => return Err(unsupported(self.site)),
        };
        self.work.summary.merge(action.summary().clone());
        Ok(Body::Leaf(action))
    }
}
