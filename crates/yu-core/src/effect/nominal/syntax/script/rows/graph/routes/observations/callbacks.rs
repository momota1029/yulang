//! Record all the evidence used by a single callback worklist. Nested
//! value and call searches read the same immutable graph. No nested
//! callback worklist is run while a boundary is being solved.
use super::*;
use std::cell::RefCell;

type Item = (Id, Arrow, Id, Id);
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

#[derive(Default)]
struct Facts {
    scans: BTreeSet<(Id, bool, Vec<Id>, Vec<Triple>)>,
    calls: BTreeSet<(Id, Vec<Id>, Vec<Id>, bool)>,
}

thread_local! {
    static FACTS: RefCell<Option<Facts>> = const { RefCell::new(None) };
}

impl Trace {
    pub(in super::super) fn begin() -> Self {
        let enabled = REPORT.with_borrow(Option::is_some);
        if enabled {
            FACTS.with_borrow_mut(|f| assert!(f.replace(Facts::default()).is_none()));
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
        a: Arrow,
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
            arrow(a),
            self.marks,
            self.suffix(work)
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

    pub(in super::super) fn visit(&mut self, item: Item, glob: bool, work: &[Item]) {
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
            state(&item),
            self.marks,
            args.join(", "),
            self.suffix(work),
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
        let facts = FACTS.with_borrow_mut(Option::take).unwrap();
        let starts = self.starts.join(", ");
        let visits = self.visits.join(", ");
        let cuts = self.cuts;
        REPORT.with_borrow_mut(|report| {
            let lines = report.as_mut().unwrap();
            let params: Vec<_> = g.parameters.iter().map(|p| (arrow(p.arrow), p.declared)).collect();
            let ports = ports::full(g);
            let next = raw::next(g);
            let forwarded = raw::forwarded(g);
            let contracts = raw::contracts(g);
            let scans: Vec<_> = facts.scans.into_iter().collect();
            let calls: Vec<_> = facts.calls.into_iter().collect();
            lines.insert(format!(
                "Yulang.CallbackEvidence.check {ports} {next:?} {forwarded:?} [{contracts}] {params:?} {scans:?} {calls:?} [{starts}] [{visits}] {cuts:?} = true"
            ));
        });
    }

    fn suffix(&self, work: &[Item]) -> Vec<State> {
        work[self.offset..].iter().map(state).collect()
    }
}

fn state(&(owner, q, result, declared): &Item) -> State {
    (owner, arrow(q), result, declared)
}

pub(super) fn scan(root: Id, follow: bool, order: &[Id], actual: &[Arrow]) {
    FACTS.with_borrow_mut(|f| {
        if let Some(f) = f {
            f.scans.insert((
                root,
                follow,
                order.to_vec(),
                actual.iter().copied().map(arrow).collect(),
            ));
        }
    });
}

pub(super) fn call(src: Id, results: &[Id], order: &[Id], hit: bool) {
    FACTS.with_borrow_mut(|f| {
        if let Some(f) = f {
            f.calls.insert((src, results.to_vec(), order.to_vec(), hit));
        }
    });
}
