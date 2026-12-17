//! Capture the original graph before either weak role can add an upper
//! demand. The two programs are replayed independently of Rust's answer.
use super::*;
use history::caps;

#[derive(Default)]
struct Report {
    first: Option<(usize, Vec<Bound>)>,
    runs: Vec<Trace>,
}

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

#[derive(Clone, Default)]
pub(in super::super) struct Trace {
    graph: Vec<Vec<Id>>,
    lower: Vec<Bound>,
    before: Vec<Option<Bound>>,
    display: Vec<Id>,
    debug: Vec<Id>,
    pops: usize,
    words: Vec<Bound>,
    order: Vec<Id>,
    reason: Option<Formatting>,
    after: Vec<Option<Bound>>,
}

pub(in super::super) fn begin(g: &Graph, display: &[Id], debug: &[Id]) -> Option<Trace> {
    REPORT.with_borrow(Option::is_some).then(|| {
        LOG.with_borrow_mut(|slot| assert!(slot.replace(Vec::new()).is_none()));
        Trace {
            graph: g.ports.iter().map(|p| p.before.clone()).collect(),
            lower: g.ports.iter().map(|p| p.lower).collect(),
            before: g.ports.iter().map(|p| p.upper).collect(),
            display: display.to_vec(),
            debug: debug.to_vec(),
            ..Trace::default()
        }
    })
}

pub(in super::super) fn gathered(pops: usize, table: &[Bound]) {
    // Other module decisions also read the lower table. Record only
    // the pass paired with this display snapshot.
    if LOG.with_borrow(Option::is_none) {
        return;
    }
    REPORT.with_borrow_mut(|slot| {
        if let Some(r) = slot {
            assert!(r.first.replace((pops, table.to_vec())).is_none());
        }
    });
}

impl Trace {
    pub(in super::super) fn finish(mut self, g: &Graph, reason: Option<Formatting>) {
        let mut passes = LOG.with_borrow_mut(|slot| slot.take().unwrap());
        assert_eq!(passes.len(), usize::from(reason.is_none()));
        self.reason = reason;
        if let Some(pass) = passes.pop() {
            self.order = pass.order;
        }
        self.after = g.ports.iter().map(|p| p.upper).collect();
        REPORT.with_borrow_mut(|slot| {
            let r = slot.as_mut().unwrap();
            (self.pops, self.words) = r.first.take().unwrap();
            r.runs.push(self);
        });
    }

    fn render(&self) -> String {
        fn bound_list(xs: &[Bound]) -> String {
            xs.iter().copied().map(lower).collect::<Vec<_>>().join(",")
        }
        let error = match self.reason {
            Some(Formatting::Display) => "some .display",
            Some(Formatting::Debug) => "some .debug",
            None => "none",
        };
        format!(
            "check ⟨#{:?}, #[{}], #[{}], ⟨{:?}, {:?}⟩, {}, #[{}], {:?}, {}, #[{}]⟩",
            self.graph,
            bound_list(&self.lower),
            caps(&self.before),
            self.display,
            self.debug,
            self.pops,
            bound_list(&self.words),
            self.order,
            error,
            caps(&self.after)
        )
    }
}

#[test]
fn check_weak_displays() {
    let prelude = Prelude::standard().unwrap();
    REPORT.with_borrow_mut(|slot| *slot = Some(Report::default()));
    for first in ["debug", "show"] {
        for second in ["debug", "show"] {
            let left = format!("x.{first}");
            let right = format!("(if true: x[0] else: 1).{second}");
            for (a, b) in [(&left, &right), (&right, &left)] {
                for call in ["", "p [true]"] {
                    let src = format!(
                        "use std::list::*\nmy id x=x\nmy render (x:list _)=({a},{b})\nour p=id render\n{call}"
                    );
                    assert_eq!(
                        prelude.compile_script(src.clone().into()).is_ok(),
                        !call.is_empty(),
                        "{src}"
                    );
                }
            }
        }
    }
    let results = REPORT.with_borrow_mut(|slot| slot.take().unwrap().runs);
    assert_eq!(results.len(), 16);
    let mut s = String::from(
        "import Yulang.WeakReplay\nopen Yulang.UnifiedInference.SccProjection.WeakDisplays.Replay\n",
    );
    for run in &results {
        s += &format!("example : {} = true := by decide +kernel\n", run.render());
    }
    let good = results.iter().find(|t| t.reason.is_none()).unwrap();
    let bad = results.iter().find(|t| t.reason.is_some()).unwrap();
    let mut reject = |src: &Trace, alter: fn(&mut Trace)| {
        let mut t = src.clone();
        alter(&mut t);
        s += &format!("example : {} = false := by decide +kernel\n", t.render());
    };
    reject(good, |t| t.pops += 1);
    reject(good, |t| t.pops -= 1);
    reject(good, |t| t.words.clear());
    reject(good, |t| t.words.fill(Bound::NEVER));
    reject(good, |t| t.order.clear());
    reject(good, |t| t.after.clone_from(&t.before));
    reject(good, |t| t.display.push(t.graph.len()));
    reject(bad, |t| t.reason = None);
    reject(bad, |t| {
        t.reason = Some(match t.reason.unwrap() {
            Formatting::Debug => Formatting::Display,
            Formatting::Display => Formatting::Debug,
        })
    });
    reject(bad, |t| t.after.clear());
    if let Some(path) = std::env::var_os("YULANG_WEAK_REPORT") {
        std::fs::write(path, s).unwrap();
    }
}
