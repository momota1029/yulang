//! Observe the input to Table::build and its complete answer, including
//! ports without a published site and the fast path that skips the table.
use super::super::routes::observations::scc::lower;
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::cell::RefCell;
use std::collections::BTreeSet;

mod chain;
mod columns;
pub(super) use chain::{Sent, sent};

#[derive(Default)]
struct Report {
    paths: chain::Reports,
    checks: BTreeSet<String>,
    instances: BTreeSet<String>,
    damaged: Option<String>,
    stale: Option<String>,
    forgotten: Option<String>,
    changed: Option<String>,
    skipped: bool,
    promoted: Option<String>,
    float: bool,
    rat: bool,
}

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

pub(super) fn recording() -> bool {
    REPORT.with_borrow(Option::is_some)
}

pub(super) fn record(g: &Graph, table: Option<&Table>) -> Option<String> {
    REPORT.with_borrow_mut(|report| {
        let r = report.as_mut()?;
        r.skipped |= table.is_none();
        let before: Vec<_> = g.before.rows(g.ports.len());
        let mut open = None;
        let mut ports = Vec::new();
        let mut targets = Vec::new();
        for (i, p) in g.ports.iter().enumerate() {
            let alternative = match g.assumed.alternatives.get(i).copied().flatten() {
                None => "none".to_string(),
                Some(b) => {
                    if g.before[i].is_empty() {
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
        Some(input)
    })
}

fn bits(v: Flags, shift: u8) -> String {
    format!("⟨{},{}⟩", v.0 & (1 << shift) != 0, v.0 & (2 << shift) != 0)
}

fn flags(v: Flags) -> String {
    format!("({}, {})", bits(v, 0), bits(v, 2))
}

pub(super) fn instance(
    cache: &Cache,
    entries: impl Iterator<Item = (Id, Base)>,
    supplied: Option<&Arguments>,
    incoming: Option<&Incoming>,
) -> Option<String> {
    let snapshot = cache.snapshot.as_deref()?;
    REPORT.with_borrow_mut(|report| {
        let r = report.as_mut()?;
        Some(observe(r, snapshot, cache, entries, supplied, incoming))
    })
}

fn observe(
    r: &mut Report,
    s: &str,
    cache: &Cache,
    entries: impl Iterator<Item = (Id, Base)>,
    supplied: Option<&Arguments>,
    incoming: Option<&Incoming>,
) -> String {
    let mut facts: Vec<_> = supplied.into_iter().flat_map(|args| args.iter()).collect();
    let mut path = chain::Frame::new(supplied, &facts);
    let plain = facts.is_empty();
    let mut args = Vec::new();
    for (i, b) in entries {
        path.entry(i, b);
        let x = Bound::scalar(b);
        args.push(format!("({i},{})", lower(x)));
        facts.push((i, Flags::encode(x, x)));
    }
    let mut targets = Vec::new();
    let mut all = Vec::new();
    let mut new = None;
    for i in 0..cache.after.len() {
        let original = cache.base.get(i);
        let answer = incoming.map_or(original, |d| cache.base.read(d, i));
        if answer != original && answer.is_some() {
            new = Some(i);
        }
        if let Some(t) = incoming {
            all.push(cache.base.flags(i).add(t.flags(i)));
        }
        targets.push(match answer {
            None => "none",
            Some(Base::Float) => "some .float",
            Some(Base::Rat) => "some .rat",
            Some(other) => panic!("unexpected target {other:?}"),
        });
    }
    let frames = r
        .paths
        .observe(s, path, &targets, incoming.map(|_| all.as_slice()));
    if plain {
        args.sort_unstable();
        r.instances.insert(format!(
                "example : Yulang.UnifiedInference.InstantiatedReplay.check {s} [{}] [{}] = true := by decide +kernel\n",
                args.join(","),targets.join(",")
            ));
    }
    let mut supplied: Vec<_> = facts
        .into_iter()
        .map(|(i, v)| format!("⟨{i},{},{}⟩", bits(v, 0), bits(v, 2)))
        .collect();
    supplied.sort_unstable();
    let supplied = supplied.join(",");
    let example = |args: &str, xs: &[&str], observed: &[Flags], expected| {
        let table = if incoming.is_some() {
            format!(
                "some [{}]",
                observed
                    .iter()
                    .copied()
                    .map(flags)
                    .collect::<Vec<_>>()
                    .join(",")
            )
        } else {
            "none".to_string()
        };
        format!(
            "example : Yulang.UnifiedInference.TransportReplay.check {s} [{args}] ([{}], {table}) = {expected} := by decide +kernel\n",
            xs.join(",")
        )
    };
    r.instances.insert(example(&supplied, &targets, &all, true));
    if !plain
        && r.stale.is_none()
        && let Some(i) = new
    {
        r.stale = Some(example("", &targets, &all, false));
        let mut wrong = targets.clone();
        wrong[i] = "none";
        r.forgotten = Some(example(&supplied, &wrong, &all, false));
    }
    // Flip an exclusion bit whose answer is still none. Passing only
    // the final keys could not distinguish the two measurements.
    if r.damaged.is_none()
        && let Some(i) = all.iter().position(|v| v.0 & 1 == 0)
    {
        all[i].0 ^= 2;
        r.damaged = Some(example(&supplied, &targets, &all, false));
    }
    frames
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
    for program in [
        "my pick p=(case just p.x: just n -> n, nil -> p.y).f\nmy alias=pick\nmy other=alias\nour read ()=other {x:1,y:2.0}\nread ()",
        "my call f x y=(f x, f(y))\n(call tag 1 2, call tag 1 2.0)",
        "my call (x:'a) (y:'a)=x.f\n(call 1 2.0, call 1 2)",
        "my pick x y=(case just x: just n -> n, nil -> y).f\npick 1 2.0",
        "my one x = tag x\nmy two x = one x\nmy three y = two y\nmy via x y=three (case just x: just z -> z, nil -> y)\nvia 1 2.0",
        "my pick x y=tag (case just x: just n -> n, nil -> y)\npick 1 2.0",
        "my pick x y=tag ((cell {a:(x,true),b:(y,true)}).a.0)\npick 1 2.0",
        "my get y {a=y}=a\nmy pick x y=tag (get y {a:x,})\npick 1 2.0",
    ] {
        let source = format!(
            "role F 'a:
    type v
    our a.f: v
impl F int {{type v=bool; our x.f=true}}
impl F float {{type v=int; our x.f=99}}
struct cell 't {{a:'t,b:'t}}
my tag x=x.f
{program}"
        );
        prelude
            .compile_script(source.as_str().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
    }
    let report = REPORT.with_borrow_mut(|r| r.take().unwrap());
    assert!(report.skipped, "missing skipped table");
    assert!(!report.instances.is_empty());
    report.paths.write();
    let stale = report.stale.expect("no fresh specialization");
    let forgotten = report.forgotten.expect("no new key");
    let promoted = report.promoted.expect("missing open cap");
    assert!(report.float && report.rat, "missing numeric target");
    let changed = report.changed.expect("missing altered measurement");
    if let Some(path) = std::env::var_os("YULANG_DISPATCH_REPORT") {
        let mut out = String::from(
            "import Yulang.InstantiatedReplay\nimport Yulang.TransportReplay\nopen Yulang.UnifiedInference.DispatchReplay\n",
        );
        out.extend(report.checks);
        out.extend(report.instances);
        out.push_str(&stale);
        out.push_str(&report.damaged.expect("missing silent corruption"));
        out.push_str(&forgotten);
        out.push_str(&changed);
        out.push_str(&promoted);
        std::fs::write(path, out).unwrap();
    }
}

// These fixtures list destinations in port order. Reconstruct the
// incoming rows and compare every slice before checking the worklist.
fn outgoing(rows: &[Vec<Id>]) -> Successors {
    let mut g = Graph::default();
    for _ in rows {
        g.port();
    }
    for (i, destinations) in rows.iter().enumerate() {
        for &j in destinations {
            g.before.push(j, i);
        }
    }
    let after = transpose(&g);
    assert_eq!(after.len(), rows.len());
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(&after[i], row);
    }
    after
}

// Compare the compiled loop and all selector masks against the path
// specification. The oracle uses a transitive closure, never a worklist.
#[test]
fn packed_matches_paths_on_three_ports() {
    let words: Vec<_> = (0u8..16)
        .map(|x| {
            let w = Flags::pack(x & 1 != 0, x & 2 != 0, x & 4 != 0, x & 8 != 0);
            assert_eq!(w.0, x);
            assert_eq!(w.has_hit(), x & 1 != 0 || x & 4 != 0);
            let expected = if x & 1 != 0 && x & 2 == 0 {
                Some(Base::Float)
            } else if x & 4 != 0 && x & 8 == 0 {
                Some(Base::Rat)
            } else {
                None
            };
            assert_eq!(w.key(), expected);
            w
        })
        .collect();
    assert!(
        Table::propagate(&outgoing(&[]), |_| unreachable!())
            .0
            .is_empty()
    );
    for graph in 0u16..512 {
        let mut reach = [[false; 3]; 3];
        let mut edges = vec![Vec::new(); 3];
        for i in 0..3 {
            reach[i][i] = true;
            for j in 0..3 {
                if graph & (1 << (3 * i + j)) != 0 {
                    reach[i][j] = true;
                    edges[i].extend([j, j]);
                }
            }
        }
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    reach[i][j] |= reach[i][k] && reach[k][j];
                }
            }
        }
        let edges = outgoing(&edges);
        for x in 0..16 {
            // As x varies, each vertex sees every mask once.
            let seed = [words[x], words[(x + 5) & 15], words[15 - x]];
            let table = Table::propagate(&edges, |i| seed[i]);
            for j in 0..3 {
                let mut expected = 0;
                for i in 0..3 {
                    if reach[i][j] {
                        expected |= seed[i].0;
                    }
                }
                assert_eq!(table.flags(j).0, expected, "{graph}/{x}/{j}");
            }
        }
    }
}

#[test]
fn compiled_delivery_keeps_exclusions_and_repeated_ports() {
    for b in [Base::Int, Base::Str, Base::Bool, Base::Rat, Base::Float] {
        let exact = Bound::scalar(b);
        assert_eq!(Flags::concrete(b), Flags::encode(exact, exact));
    }
    let edges = outgoing(&[vec![], vec![], vec![1]]);
    let received = Table::receive(
        &edges,
        [(0, Base::Int), (2, Base::Bool)].into_iter(),
        [].into_iter(),
    );
    let links = [(0, 0), (1, 1), (2, 1)];
    let negative = received.transmit(None, &links);
    assert_eq!(negative, [(1, Flags::concrete(Base::Bool)); 2]);
    let later = Table::receive(
        &edges,
        [(0, Base::Rat), (0, Base::Float), (2, Base::Float)].into_iter(),
        negative.into_iter(),
    );
    assert_eq!(later.get(0), Some(Base::Float));
    assert_eq!(later.get(1), None);
    assert_eq!(later.get(2), Some(Base::Float));
    let all = received.transmit(Some(&Incoming::Dense(later)), &links);
    assert_eq!(all.len(), 3);
    assert_eq!(all[0].1.key(), Some(Base::Float));
    assert_eq!(all[1].1.key(), None);
    assert_eq!(all[2].1.key(), None);
}
