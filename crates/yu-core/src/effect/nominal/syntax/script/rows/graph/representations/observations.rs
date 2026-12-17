//! Observe the input to Table::build and its complete answer, including
//! ports without a published site and the fast path that skips the table.
use super::super::routes::observations::scc::lower;
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::cell::RefCell;
use std::collections::BTreeSet;

#[derive(Default)]
struct Report {
    checks: BTreeSet<String>,
    changed: Option<String>,
    skipped: bool,
    promoted: Option<String>,
    float: bool,
    rat: bool,
}

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

pub(super) fn record(g: &Graph, table: Option<&Table>) {
    REPORT.with_borrow_mut(|report| {
        let Some(r) = report else { return };
        r.skipped |= table.is_none();
        let before: Vec<_> = g.ports.iter().map(|p| &p.before).collect();
        let mut open = None;
        let mut ports = Vec::new();
        let mut targets = Vec::new();
        for (i, p) in g.ports.iter().enumerate() {
            let alternative = match g.assumed.alternatives.get(i).copied().flatten() {
                None => "none".to_string(),
                Some(b) => {
                    if p.before.is_empty() {
                        open = Some(i);
                    }
                    format!("some {}", lower(b))
                }
            };
            ports.push(format!("⟨{},{alternative}⟩", lower(p.lower)));
            targets.push(match table.and_then(|t| t.get(i)) {
                None => "none",
                Some(Base::Float) => {
                    r.float = true;
                    "some .float"
                }
                Some(Base::Rat) => {
                    r.rat = true;
                    "some .rat"
                }
                Some(other) => panic!("unexpected target {other:?}"),
            });
        }
        let input = format!("⟨#{before:?}, #[{}]⟩", ports.join(","));
        let example = |xs: &[&str], expected| {
            format!(
                "example : check {input} [{}] = {expected} := by decide +kernel\n",
                xs.join(",")
            )
        };
        r.checks.insert(example(&targets, true));
        // The upper endpoint of a premise alone cannot fix the key.
        if r.promoted.is_none()
            && let Some(i) = open
        {
            assert_eq!(targets[i], "none");
            let mut wrong = targets.clone();
            wrong[i] = if g.ports[i].lower.scalars.contains(Base::Float) {
                "some .float"
            } else {
                "some .rat"
            };
            r.promoted = Some(example(&wrong, false));
        }
        // Delete a real positive answer, keeping the graph and length intact.
        if r.changed.is_none()
            && let Some(i) = targets.iter().position(|&t| t != "none")
        {
            targets[i] = "none";
            r.changed = Some(example(&targets, false));
        }
    });
}

#[test]
fn check_dispatch_traces() {
    let prelude = Prelude::standard().unwrap();
    REPORT.with_borrow_mut(|r| *r = Some(Report::default()));
    // Regressions from script_rows/prerequisites/{representations,observations}.
    for source in [
        r#"role F 'a:
    type v
    our a.f: v
impl F int {type v=bool; our x.f=true}
impl F float {type v=int; our x.f=99}
impl F rat {type v=str; our x.f = "rat"}
my tag x=x.f
my other {a=1 / 2}=a
our read ()=(tag (other(a=1)),tag (other(a=1.5)),tag 1)
read ()"#,
        "act ask:
    our get: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}
impl F bool {type v=int; type e=[]; our x.f=1}
struct w 't {x:'t}
impl F (w 't) where F('t,v=float):
    type v=int
    type e=[]
    our p.f=(if true: p.x.f else: 1.0).f
our read ()=(w {x:true}).f
catch read (): ask::get(),_ -> 42",
        "our f(n: int, x) = if n == 0: 1.0 else: g(n - 1, x)
our g(n: int, x) = if n == 0: x else: f(n - 1, x)
say (f(3, 1))",
    ] {
        prelude
            .inspect_at(source.into(), None)
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
    }
    let report = REPORT.with_borrow_mut(|r| r.take().unwrap());
    assert!(report.skipped, "missing skipped table");
    let promoted = report.promoted.expect("missing open cap");
    assert!(report.float && report.rat, "missing numeric target");
    let changed = report.changed.expect("missing altered measurement");
    if let Some(path) = std::env::var_os("YULANG_DISPATCH_REPORT") {
        let mut out = String::from(
            "import Yulang.DispatchReplay\nopen Yulang.UnifiedInference.DispatchReplay\n",
        );
        out.extend(report.checks);
        out.push_str(&changed);
        out.push_str(&promoted);
        std::fs::write(path, out).unwrap();
    }
}
