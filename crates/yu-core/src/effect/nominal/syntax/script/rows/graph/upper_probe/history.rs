//! Record causes, never reconstructed demands. Cloning a Graph copies
//! its prefix. The next pass on a probe cannot alter the original log.
use super::*;

#[derive(Default)]
struct Report {
    passes: BTreeSet<String>,
    roots: Vec<Root>,
    published: Vec<String>,
    observed_publications: Vec<String>,
    altered_publication: Option<String>,
    mutations: Vec<String>,
    alter_pass: bool,
    tested_store_omission: bool,
}

#[derive(Clone)]
struct Root {
    // A strong reference prevents pointer reuse between generalization
    // and publication. Do not match by type, by cap or by spelling.
    identity: Arc<Ty>,
    index: Id,
    events: Vec<Event>,
    sweeps: Vec<SweepObservation>,
    shapes: Vec<String>,
}

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

pub(super) fn active() -> bool {
    REPORT.with_borrow(Option::is_some)
}

fn cap(x: Option<Bound>) -> String {
    x.map_or_else(|| "none".into(), |b| format!("some {}", lower(b)))
}

pub(super) fn caps(xs: &[Option<Bound>]) -> String {
    xs.iter().copied().map(cap).collect::<Vec<_>>().join(",")
}

#[derive(Clone)]
enum Event {
    Fresh,
    Copy(Id),
    Use(Id, Bound),
    Sweep(Vec<Vec<Id>>, Vec<Id>),
}

fn history(events: &[Event]) -> String {
    events
        .iter()
        .rev()
        .map(|event| match event {
            Event::Fresh => ".fresh".into(),
            Event::Copy(i) => format!(".copy {i}"),
            Event::Use(i, b) => format!(".use {i} {}", lower(*b)),
            Event::Sweep(g, order) => format!(".sweep #{g:?} {order:?}"),
        })
        .collect::<Vec<_>>()
        .join(",")
}

#[derive(Clone)]
struct SweepObservation {
    before: Vec<Option<Bound>>,
    after: Vec<Option<Bound>>,
    writes: Vec<Write>,
}

impl SweepObservation {
    fn lean(&self) -> String {
        format!(
            "⟨[{}], [{}], [{}]⟩",
            caps(&self.before),
            caps(&self.after),
            write_text(&self.writes),
        )
    }
}

#[derive(Clone, Default)]
pub(super) struct Log {
    ports: usize,
    events: Vec<Event>,
    sweeps: Vec<SweepObservation>,
}

impl Log {
    pub(super) fn fresh(&mut self, i: Id) {
        if active() {
            assert_eq!(self.ports, i);
            self.ports += 1;
            self.events.push(Event::Fresh);
        }
    }

    pub(super) fn copy(&mut self, src: Id, to: Id) {
        if active() {
            assert_eq!(self.ports, to + 1);
            assert!(matches!(self.events.pop(), Some(Event::Fresh)));
            self.events.push(Event::Copy(src));
        }
    }

    pub(super) fn require(&mut self, i: Id, b: Bound) {
        if active() {
            self.events.push(Event::Use(i, b));
        }
    }

    fn checkpoint(&self, s: &Sample, writes: &[Write]) -> String {
        format!(
            "checkpointWithWrites [{}] [{}] #{:?} {:?} [{}] [{}]",
            history(&self.events),
            caps(&s.before),
            s.graph,
            s.order,
            caps(&s.after),
            write_text(writes),
        )
    }

    pub(super) fn finish(&mut self, s: &Sample) {
        REPORT.with_borrow_mut(|slot| {
            let report = slot.as_mut().unwrap();
            report.passes.insert(self.checkpoint(s, &s.writes));
            if !report.tested_store_omission
                && !s.writes.is_empty()
                && self.events.iter().any(|e| matches!(e, Event::Sweep(..)))
            {
                report.mutations.push(self.checkpoint(s, &s.writes[1..]));
                report.tested_store_omission = true;
            }
            if std::mem::take(&mut report.alter_pass) {
                let mut changed = self.clone();
                changed.events.retain(|e| !matches!(e, Event::Sweep(..)));
                report.mutations.push(changed.checkpoint(s, &s.writes));
                let mut changed = self.clone();
                changed.events.retain(|e| !matches!(e, Event::Use(..)));
                report.mutations.push(changed.checkpoint(s, &s.writes));
                let mut changed = self.clone();
                for e in &mut changed.events {
                    if matches!(e, Event::Copy(_)) {
                        *e = Event::Fresh;
                    }
                }
                report.mutations.push(changed.checkpoint(s, &s.writes));
            }
        });
        self.events
            .push(Event::Sweep(s.graph.clone(), s.order.clone()));
        self.sweeps.push(SweepObservation {
            before: s.before.clone(),
            after: s.after.clone(),
            writes: s.writes.clone(),
        });
    }
}

fn shapes(g: &Graph) -> Vec<String> {
    g.ports
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if let Some(a) = p.arrow {
                format!(".arrow {} {}", a.input, a.output)
            } else if let Some((_, item)) = g.variants.get(&i) {
                format!(".variant {item}")
            } else if let Some(item) = g.lists.get(&i) {
                format!(".list {item}")
            } else if let Some(fields) = g.products.get(&i) {
                let positive = fields.values().copied().collect::<Vec<_>>();
                let negative = fields
                    .iter()
                    .filter(|(key, _)| g.exposes(i, key))
                    .map(|(_, v)| *v)
                    .collect::<Vec<_>>();
                format!(".product {positive:?} {negative:?}")
            } else {
                format!(".leaf {}", g.named_values.get(&i).copied().unwrap_or(i))
            }
        })
        .collect()
}

pub(in super::super) fn ready(g: &Graph, index: Id, ty: &Ty) {
    REPORT.with_borrow_mut(|slot| {
        let Some(report) = slot else { return };
        if let Ty::Arrow(input, _, _) = ty {
            report.roots.push(Root {
                identity: input.clone(),
                index,
                events: g.upper_uses.trace.events.clone(),
                sweeps: g.upper_uses.trace.sweeps.clone(),
                shapes: shapes(g),
            });
        }
    });
}

fn tokens(ty: &Ty, out: &mut Vec<String>) {
    match ty {
        Ty::Input(i, b) => out.push(format!("(.input {i},{})", cap(*b))),
        Ty::Output(_, _) => out.push("(.output,none)".into()),
        Ty::Arrow(x, _, y) => {
            out.push("(.arrow,none)".into());
            tokens(x, out);
            tokens(y, out);
        }
        Ty::List(i, x, b, _) => {
            out.push(format!("(.list {i},{})", cap(*b)));
            tokens(x, out);
        }
        Ty::Enum(_, x) => {
            out.push("(.variant,none)".into());
            tokens(x, out);
        }
        Ty::Product(xs, _) => {
            out.push(format!("(.product {},none)", xs.len()));
            for x in xs.values() {
                tokens(x, out);
            }
        }
        Ty::Packed(_) | Ty::Union(_) => panic!("outside upper-slot probe {ty:?}"),
    }
}

impl Root {
    fn check(&self, actual: &[String]) -> String {
        format!(
            "check [{}] #[{}] {} [{}]",
            history(&self.events),
            self.shapes.join(","),
            self.index,
            actual.join(",")
        )
    }
}

impl Root {
    fn check_with_writes(&self, actual: &[String]) -> String {
        let observations = self
            .sweeps
            .iter()
            .rev()
            .map(SweepObservation::lean)
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "checkWithWrites [{}] #[{}] {} [{}] [{}]",
            history(&self.events),
            self.shapes.join(","),
            self.index,
            actual.join(","),
            observations,
        )
    }
}

impl Report {
    fn read(&mut self, scheme: &Scheme, closes_displays: bool) {
        let Ty::Arrow(input, _, _) = &scheme.ty else {
            panic!("arrow expected")
        };
        let matches: Vec<_> = self
            .roots
            .iter()
            .filter(|r| Arc::ptr_eq(&r.identity, input))
            .collect();
        let &[root] = matches.as_slice() else {
            panic!("expected one matching producer, found {}", matches.len())
        };
        let mut xs = Vec::new();
        tokens(&scheme.ty, &mut xs);
        self.published.push(root.check(&xs));
        self.observed_publications.push(root.check_with_writes(&xs));
        if self.altered_publication.is_none() {
            let mut changed = root.clone();
            // Corrupt a strictly earlier sweep while retaining every
            // snapshot, event, root, and published token.
            if let Some(observation) = changed
                .sweeps
                .iter_mut()
                .rev()
                .skip(1)
                .find(|o| !o.before.is_empty())
            {
                if observation.writes.is_empty() {
                    // The logger never emits a store when the cap is
                    // unchanged. Applying such a record alone is not
                    // sufficient to notice the forgery.
                    let cap = observation.before[0];
                    observation.writes.push((0, 0, cap, cap, cap));
                } else {
                    observation.writes.remove(0);
                }
                self.altered_publication = Some(changed.check_with_writes(&xs));
            }
        }
        // A pass can already have produced a store mutation. Independently
        // exercise the projection of the first published scheme.
        if self.published.len() == 1 {
            let i = xs
                .iter()
                .position(|s| s.starts_with("(.input ") && s.contains("some"))
                .unwrap();
            let mut altered = xs.clone();
            altered[i] = format!("{},none)", xs[i].split_once(',').unwrap().0);
            self.mutations.push(root.check(&altered));
            altered.remove(i);
            self.mutations.push(root.check(&altered));
            let mut changed = root.clone();
            changed.shapes[root.index] = ".leaf 0".into();
            self.mutations.push(changed.check(&xs));
        }
        // Omit the entire weak receiver pass, including its closing
        // sweep. The prior module solve cannot justify that cap.
        if closes_displays {
            let mut changed = root.clone();
            assert!(matches!(changed.events.pop(), Some(Event::Sweep(..))));
            assert!(matches!(changed.events.last(), Some(Event::Use(..))));
            while matches!(changed.events.last(), Some(Event::Use(..))) {
                changed.events.pop();
            }
            self.mutations.push(changed.check(&xs));
        }
    }
}

#[test]
fn check_upper_history() {
    let prelude = Prelude::standard().unwrap();
    REPORT.with_borrow_mut(|slot| *slot = Some(Report::default()));
    let weak = "my id x=x\nmy render x=x.debug\nour p=id render\np 33";
    for source in [
        "act ask:\n    our first: float -> int\n    our second: rat -> int\nour choose b x = if b: ask::first x else: ask::second x",
        "our choose b x y = if b: x else: y",
        "our apply f x = f x",
        "our pairs (x:int) b = (x, if b: x else: 3)",
        "our force (x:[_] int) = x",
        "our both (xs:list int) = xs",
        weak,
    ] {
        let script = prelude
            .compile_script(source.into())
            .unwrap_or_else(|e| panic!("{source} {e:?}"));
        let [(_, s)] = script.schemes() else {
            panic!("one public entry for {source}")
        };
        REPORT.with_borrow_mut(|slot| {
            let report = slot.as_mut().unwrap();
            report.read(s, source == weak);
            report.roots.clear();
        });
    }

    let mut g = Graph::default();
    let a = g.port();
    let b = g.port();
    g.ports[b].before.push(a);
    g.require(b, Bound::scalar(Base::Float));
    g.propagate_upper_bounds();
    let d = g.forced_value(a);
    assert_eq!(
        g.align_products(&mut width::Width::default(), None),
        Some(true)
    );
    // This pass can only recover the copied domain if the earlier
    // int/rat/float demand was already propagated along the old edge.
    REPORT.with_borrow_mut(|slot| slot.as_mut().unwrap().alter_pass = true);
    g.propagate_upper_bounds();
    let mut probe = g.probe();
    probe.require(d, Bound::scalar(Base::Bool));
    probe.propagate_upper_bounds();
    g.require(d, Bound::scalar(Base::Rat));
    g.propagate_upper_bounds();
    assert_eq!(g.ports[a].upper, Some(Bound::scalar(Base::Rat)));
    assert_eq!(probe.ports[a].upper, Some(Bound::NEVER));
    let report = REPORT.with_borrow_mut(|slot| slot.take().unwrap());
    assert_eq!(report.published.len(), 7);
    assert!(report.tested_store_omission);
    assert_eq!(report.mutations.len(), 8);
    assert_eq!(report.observed_publications.len(), report.published.len());
    let altered_publication = report
        .altered_publication
        .expect("a public producer with more than one sweep");
    if let Some(path) = std::env::var_os("YULANG_UPPER_HISTORY") {
        let mut output = String::from(
            "import Yulang.UpperPublication\nopen Yulang.UnifiedInference.SccProjection.Upper.History\n",
        );
        for expression in report
            .passes
            .iter()
            .chain(&report.published)
            .chain(&report.observed_publications)
        {
            output.push_str(&format!(
                "example : {expression} = true := by decide +kernel\n"
            ));
        }
        for expression in report.mutations.into_iter().chain([altered_publication]) {
            output.push_str(&format!(
                "example : {expression} = false := by decide +kernel\n"
            ));
        }
        std::fs::write(path, output).unwrap();
    }
}
