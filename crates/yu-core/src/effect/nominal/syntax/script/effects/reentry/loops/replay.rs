//! Check the actual input tables, copy edges, visit order and final
//! dispatch sites with ClosureCopies.Replay.exact.
use super::*;
use std::{cell::RefCell, fmt::Write};

type Graph = Vec<(usize, Vec<usize>, Vec<usize>)>;

thread_local! {
    static REPORTS: RefCell<Option<String>> = const { RefCell::new(None) };
}

fn sites(d: &Driver<'_>, i: usize) -> Vec<usize> {
    d.effects.closures[&i]
        .iter()
        .flat_map(|v| std::iter::once(v.tag).chain(v.other.iter().copied()))
        .collect()
}

pub(super) fn graph(d: &Driver<'_>, writes: &BTreeMap<usize, Vec<usize>>) -> Graph {
    if REPORTS.with_borrow(Option::is_none) {
        return Vec::new();
    }
    let mut rows = BTreeMap::new();
    for (&root, inputs) in writes {
        let mut copies = Vec::new();
        for &slot in inputs {
            let source = d.effects.origin(slot);
            copies.push(source);
            if !writes.contains_key(&source) {
                let edges = d
                    .effects
                    .returns
                    .roots
                    .get(&source)
                    .copied()
                    .into_iter()
                    .collect::<Vec<_>>();
                rows.insert(source, (source, sites(d, source), edges));
            }
        }
        rows.insert(root, (root, sites(d, root), copies));
    }
    rows.into_values().collect()
}

pub(super) fn record(d: &Driver<'_>, g: &Graph, root: usize, path: &[usize]) {
    REPORTS.with_borrow_mut(|sink| {
        let Some(report) = sink else { return };
        assert_eq!(path.first(), Some(&root));
        writeln!(
            report,
            "example : check {g:?} {root} {:?} {:?} = true := by decide +kernel",
            &path[1..],
            sites(d, root)
        )
        .unwrap();
    });
}

#[test]
fn check_closure_copies() {
    let lib = Prelude::standard().unwrap();
    let mut report =
        String::from("import Yulang.ClosureCopies\nopen Yulang.ClosureCopies.Replay\n");
    for body in [
        r"my f=(0..<3).fold leaf: \child i -> \x -> child x+i
f 5",
        r"my f=(0..<3).fold leaf: \child i -> if i==1: child else: (\x -> child x+i)
f 5",
        r"my $f=leaf
for i in 0..<3:
    my child= $f
    say (child i)
    &f= \x -> child x+i
$f 4",
        r"my $f=leaf
my $g=inc
for i in 0..<3:
    my child= $f
    &f= $g
    &g= child
($f 4,$g 5)",
        r"my $f=leaf
my $g=inc
for i in 0..<3:
    my child= $f
    &f= $g
    &g= \x -> child x+1
($f 4,$g 5)",
    ] {
        let src = format!("my leaf x=x\nmy inc x=x+1\n{body}");
        REPORTS.set(Some(String::new()));
        lib.compile_script(src.clone().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let mut rows = REPORTS.take().unwrap();
        assert!(!rows.is_empty(), "{src}");
        rows.push('\n');
        report.push_str(&rows);
    }
    // Missing an edge, inventing a predecessor, dropping the initial
    // value and including an unrelated tag must each fail the replay.
    for (visited, table) in [
        (vec![], vec![3]),
        (vec![2, 1], vec![3, 4]),
        (vec![1], vec![4]),
        (vec![1], vec![3, 4, 5]),
    ] {
        writeln!(report,"example : check [(0,[3],[1]), (1,[4],[0])] 0 {visited:?} {table:?} = false := by decide +kernel").unwrap();
    }
    if let Ok(path) = std::env::var("YULANG_CLOSURE_COPIES") {
        std::fs::write(path, report).unwrap();
    }
}
