//! Record all the evidence used by a single callback worklist. Nested
//! value and call searches read the same immutable graph. No nested
//! callback worklist is run while a boundary is being solved.
use super::*;

type Item = (Id, Arrow, CallTarget, Id);
type State = (Id, Triple, Id, Id);
type Mark = (Triple, bool);
type Argument = (Triple, bool, Option<Vec<Triple>>);

#[derive(Default)]
pub(in super::super) struct Trace {
    enabled: bool,
    offset: usize,
    marks: Vec<Mark>,
    args: Vec<Argument>,
    requests: Vec<(Triple, Id)>,
    starts: Vec<String>,
    visits: Vec<String>,
    cuts: Vec<(Triple, Vec<Id>)>,
}

impl Trace {
    pub(in super::super) fn begin(g: &Graph) -> Self {
        let enabled = g.replay.is_some();
        if let Some(log) = &g.replay {
            log.pass.borrow_mut().worklist = true;
        }
        Self {
            enabled,
            ..Self::default()
        }
    }

    pub(in super::super) fn mark(&mut self, a: Arrow, active: bool) {
        if self.enabled {
            self.marks.push((arrow(a), active));
        }
    }

    pub(in super::super) fn seed(
        &mut self,
        g: &Graph,
        a: Stage,
        declared: Id,
        returned: &HashSet<Id>,
        work: &[Item],
    ) {
        if !self.enabled {
            return;
        }
        let mut stops: Vec<_> = returned.iter().copied().collect();
        stops.sort_unstable();
        self.starts.push(format!(
            "({:?}, {declared}, {stops:?}, {:?}, {:?})",
            arrow(a.witness(g)),
            self.marks,
            self.suffix(g, work)
        ));
        self.offset = work.len();
        self.marks.clear();
    }

    pub(in super::super) fn pop(&mut self, len: usize) {
        self.offset = len;
    }

    pub(in super::super) fn argument(&mut self, f: Arrow, active: bool, leaf: bool) {
        if self.enabled {
            self.args.push((arrow(f), active, (!leaf).then(Vec::new)));
        }
    }

    pub(in super::super) fn nested(&mut self, x: Arrow) {
        if self.enabled {
            let children = &mut self.args.last_mut().unwrap().2;
            children.as_mut().unwrap().push(arrow(x));
        }
    }

    pub(in super::super) fn request(&mut self, f: Arrow, owner: Id) {
        if self.enabled {
            self.requests.push((arrow(f), owner));
        }
    }

    pub(in super::super) fn visit(&mut self, g: &Graph, item: Item, glob: bool, work: &[Item]) {
        if !self.enabled {
            return;
        }
        let args: Vec<_> = self
            .args
            .drain(..)
            .map(|(f, b, xs)| format!("({f:?}, {b}, {})", option(xs)))
            .collect();
        self.visits.push(format!(
            "({:?}, {glob}, {:?}, [{}], {:?}, {:?})",
            state(g, &item),
            self.marks,
            args.join(", "),
            self.suffix(g, work),
            self.requests
        ));
        self.marks.clear();
        self.requests.clear();
    }

    pub(in super::super) fn cut(&mut self, f: Arrow, grants: &[Id]) {
        if self.enabled {
            self.cuts.push((arrow(f), grants.to_vec()));
        }
    }

    pub(in super::super) fn finish(self, g: &Graph) {
        if !self.enabled {
            return;
        }
        let starts = self.starts.join(", ");
        let visits = self.visits.join(", ");
        let cuts = self.cuts;
        g.replay.as_ref().unwrap().pass.borrow_mut().callbacks =
            Some(format!("[{starts}], [{visits}], {cuts:?}"));
    }

    fn suffix(&self, g: &Graph, work: &[Item]) -> Vec<State> {
        work[self.offset..].iter().map(|i| state(g, i)).collect()
    }
}

fn state(g: &Graph, &(owner, q, result, declared): &Item) -> State {
    (owner, arrow(q), result.witness(g), declared)
}
