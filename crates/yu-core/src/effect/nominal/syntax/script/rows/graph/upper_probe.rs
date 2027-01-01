//! Observe every pop in an upper pass. Preserve individual demands
//! at the source port, before Port::meet combines them.
pub(super) mod history;
pub(super) mod sparse;
pub(super) mod weak;
use super::*;
use crate::effect::nominal::syntax::Prelude;
use routes::observations::scc::lower;
use std::cell::RefCell;
use std::collections::BTreeSet;

thread_local! {
    static LOG: RefCell<Option<Vec<Sample>>> = const { RefCell::new(None) };
}

#[derive(Clone, Default)]
pub(super) struct Inputs {
    per_port: Vec<Vec<Bound>>,
    trace: history::Log,
}

impl Inputs {
    pub(super) fn fresh(&mut self, i: Id) {
        self.trace.fresh(i);
    }

    pub(super) fn add(&mut self, i: Id, b: Bound) {
        self.trace.require(i, b);
        if LOG.with_borrow(Option::is_some) {
            if i >= self.per_port.len() {
                self.per_port.resize_with(i + 1, Vec::new);
            }
            self.per_port[i].push(b);
        }
    }

    pub(super) fn copy(&mut self, source: Id, to: Id) {
        self.trace.copy(source, to);
        if let Some(xs) = self.per_port.get(source).cloned() {
            self.per_port.resize_with(to + 1, Vec::new);
            self.per_port[to] = xs;
        }
    }
}

type Write = (Id, Id, Option<Bound>, Option<Bound>, Option<Bound>);

pub(super) struct Sample {
    graph: Vec<Vec<Id>>,
    demands: Vec<Vec<Bound>>,
    before: Vec<Option<Bound>>,
    pub(super) order: Vec<Id>,
    after: Vec<Option<Bound>>,
    pub(super) writes: Vec<Write>,
    lower: Vec<Bound>,
    comparisons: Vec<bool>,
}

pub(super) fn recording() -> bool {
    LOG.with_borrow(Option::is_some) || history::active()
}

pub(super) fn begin(g: &Graph) -> Option<Sample> {
    let sample = LOG.with_borrow(Option::is_some);
    (sample || history::active()).then(|| {
        let mut demands = g.upper_uses.per_port.clone();
        if sample {
            demands.resize_with(g.ports.len(), Vec::new);
        }
        Sample {
            graph: (0..g.ports.len()).map(|i| g.before[i].to_vec()).collect(),
            demands,
            before: g.ports.iter().map(|p| p.upper).collect(),
            order: Vec::new(),
            after: Vec::new(),
            writes: Vec::new(),
            lower: g.ports.iter().map(|p| p.lower).collect(),
            comparisons: Vec::new(),
        }
    })
}

// Execute the incremental path first, then replay the cold schedule
// for the existing Lean observers. Compare raw masks, even on failure.
pub(super) fn compare_resumed(g: &mut Graph, mut before: Vec<Option<Bound>>) {
    for (p, cap) in g.ports.iter_mut().zip(&mut before) {
        std::mem::swap(&mut p.upper, cap);
    }
    g.propagate_upper_bounds();
    for (i, (p, cap)) in g.ports.iter().zip(before).enumerate() {
        assert_eq!(p.upper, cap, "resumed upper bound at port {i}");
    }
}

impl Sample {
    pub(super) fn finish(mut self, g: &mut Graph) {
        for p in g.ports.iter() {
            self.after.push(p.upper);
            self.comparisons.push(p.accepts_lower());
        }
        if history::active() {
            g.upper_uses.trace.finish(&self);
            return;
        }
        // A later pass can add edges or uses. Reconstruct prior demand
        // sets by ordinary graph walks, independent of the worklist,
        // without collapsing different masks into one synthetic use.
        g.upper_uses.per_port = self.demands.clone();
        for (i, ds) in self.demands.iter().enumerate() {
            if !ds.is_empty() {
                visit(
                    i,
                    |j| &self.graph[j],
                    |j| {
                        for &d in ds {
                            if !g.upper_uses.per_port[j].contains(&d) {
                                g.upper_uses.per_port[j].push(d);
                            }
                        }
                    },
                );
            }
        }
        LOG.with_borrow_mut(|log| log.as_mut().unwrap().push(self));
    }

    fn expression(&self) -> String {
        fn cap(x: Option<Bound>) -> String {
            x.map_or_else(|| "none".into(), |b| format!("some {}", lower(b)))
        }
        fn caps(xs: &[Option<Bound>]) -> String {
            xs.iter().copied().map(cap).collect::<Vec<_>>().join(",")
        }
        fn values(xs: &[Bound]) -> String {
            xs.iter().copied().map(lower).collect::<Vec<_>>().join(",")
        }
        let demands = self
            .demands
            .iter()
            .map(|ds| format!("[{}]", values(ds)))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "measureWrites ⟨#{:?}, #[{}], [{}], {:?}, [{}], #[{}], {:?}⟩ {} [{}]",
            self.graph,
            demands,
            caps(&self.before),
            self.order,
            caps(&self.after),
            values(&self.lower),
            self.comparisons,
            self.lower.iter().all(|x| !x.range),
            write_text(&self.writes),
        )
    }
}

fn write_text(writes: &[Write]) -> String {
    fn cap(x: Option<Bound>) -> String {
        x.map_or_else(|| "none".into(), |b| format!("some {}", lower(b)))
    }
    writes
        .iter()
        .map(|&(i, j, old, sent, installed)| {
            format!("({i},{j},{},{},{})", cap(old), cap(sent), cap(installed))
        })
        .collect::<Vec<_>>()
        .join(",")
}

#[test]
fn check_upper_passes() {
    let prelude = Prelude::standard().unwrap();
    LOG.with_borrow_mut(|log| *log = Some(Vec::new()));
    for source in [
        "our choose b x y = if b: x else: y",
        "act ask:\n    our first: float -> int\n    our second: rat -> int\nour choose b x = if b: ask::first x else: ask::second x",
        "act ask:\n    our read: int -> int\nour choose x = ask::read (if true: x else: 3)",
        "our first x = if x: 1 else: 2.5\nour second x = first x",
        "our choose b x y = (if b: x else: y) 1",
    ] {
        prelude
            .compile_script(source.into())
            .unwrap_or_else(|e| panic!("{source} {e:?}"));
    }
    assert!(
        prelude
            .compile_script("our wrong = if 1: 0 else: 2".into())
            .is_err()
    );
    let mut samples = LOG.with_borrow_mut(|log| log.take().unwrap());
    let mut negative = Vec::new();
    let rejected = samples
        .iter_mut()
        .find(|s| s.comparisons.contains(&false))
        .expect("a real script must fail a lower comparison");
    let site = rejected.comparisons.iter().position(|&x| !x).unwrap();
    let saved = rejected.after[site].take().unwrap();
    negative.push(rejected.expression());
    rejected.after[site] = Some(saved);
    let last = rejected.order.pop().unwrap();
    negative.push(rejected.expression());
    rejected.order.push(last);

    // All three alterations preserve the original observations.
    let ran = samples
        .iter_mut()
        .find(|s| !s.writes.is_empty())
        .expect("an actual compiled script must change an upper cap");
    let write = ran.writes.remove(0);
    negative.push(ran.expression());
    ran.writes.insert(0, write);
    ran.writes[0].0 = ran.graph.len();
    negative.push(ran.expression());
    ran.writes[0] = write;
    ran.writes[0].4 = write.2;
    negative.push(ran.expression());
    ran.writes[0] = write;

    // Repeated edges, a cycle, self references, a later restriction,
    // a copied domain, a non-public incompatible input and a free port.
    LOG.with_borrow_mut(|log| *log = Some(Vec::new()));
    let mut g = Graph::default();
    let a = g.literal(Bound::scalar(Base::Rat));
    let b = g.port();
    let c = g.port();
    g.port();
    g.before.push(a, b);
    g.before.extend(b, [b, a, a]);
    g.before.push(c, b);
    g.require(c, Bound::scalar(Base::Float).join(Bound::RANGE));
    g.require(c, Bound::scalar(Base::Rat).join(Bound::UNIT));
    g.propagate_upper_bounds();
    let d = g.forced_value(c);
    assert_eq!(
        g.align_products(&mut width::Width::default(), None),
        Some(true)
    );
    g.require(d, Bound::scalar(Base::Bool));
    g.propagate_upper_bounds();
    let mut hand = LOG.with_borrow_mut(|log| log.take().unwrap());
    let [first, second] = hand.as_slice() else {
        panic!("expected two passes");
    };
    assert_eq!(first.after[a], Some(Bound::scalar(Base::Rat)));
    assert_eq!(second.after[a], Some(Bound::NEVER));
    samples.append(&mut hand);

    let positive: BTreeSet<_> = samples.iter().map(Sample::expression).collect();
    let sample = samples.last_mut().unwrap();
    sample.comparisons[a] = !sample.comparisons[a];
    negative.push(sample.expression());
    sample.comparisons[a] = !sample.comparisons[a];
    sample.order.swap(0, 1);
    negative.push(sample.expression());
    sample.order.swap(0, 1);
    let saved = sample.after[a].take();
    negative.push(sample.expression());
    sample.after[a] = saved;
    let saved = sample.before[d].take();
    negative.push(sample.expression());
    sample.before[d] = saved;
    let saved = sample.demands[d].pop().unwrap();
    negative.push(sample.expression());
    sample.demands[d].push(saved);
    sample.graph[d].clear();
    negative.push(sample.expression());

    if let Some(path) = std::env::var_os("YULANG_UPPER_REPORT") {
        let mut proof = String::from(
            "import Yulang.UpperReplay\nopen Yulang.UnifiedInference.SccProjection.Upper.Replay\n",
        );
        for (set, expected) in [
            (positive.into_iter().collect::<Vec<_>>(), true),
            (negative, false),
        ] {
            for expr in set {
                proof.push_str(&format!(
                    "example : {expr} = {expected} := by decide +kernel\n"
                ));
            }
        }
        std::fs::write(path, proof).unwrap();
    }
}
