//! ComparisonInputs.check_iff. Inspect the operand ports on each actual
//! instantiation, before this caller connects its argument expressions.
use super::*;
use std::fmt::Write;

thread_local! {
    static REPORTS: RefCell<Option<Vec<Vec<usize>>>> = const { RefCell::new(None) };
}

pub(in super::super::super) fn opened(g: &Graph, site: Option<&Node>, root: CallTarget) {
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        let Some(site) = site.filter(|s| s.text() == "compare_later") else {
            return;
        };
        let mut args = Vec::new();
        let mut curr = root;
        while let Some(arrow) = curr.arrow(g) {
            args.push(arrow.input);
            curr = arrow.output.into();
        }
        assert_eq!(args.len(), 3);
        for (a, b, kind) in &g.comparisons {
            if !matches!(kind, Comparison::Order {site: Some(s), ..} if s == site) {
                continue;
            }
            let mut ids = Vec::new();
            let mut todo = vec![*a, *b];
            let mut seen = PortSet::default();
            while let Some(i) = todo.pop() {
                if !seen.insert(i) {
                    continue;
                }
                if let Some(index) = args.iter().position(|&p| p == i) {
                    ids.push(index);
                } else {
                    let n = todo.len();
                    todo.extend(g.pending.iter().filter_map(|&(s, t)| (t == i).then_some(s)));
                    assert!(todo.len() > n, "disconnected comparison input {i}");
                }
            }
            ids.sort_unstable();
            reports.push(ids);
        }
    });
}

#[test]
fn check_comparison_sources() {
    let p = Prelude::standard().unwrap();
    let mut text = String::from("import Yulang.ComparisonInputs\nopen Yulang.ComparisonInputs\n");
    let mut count = 0;
    for (body, left, right) in [
        ("x < y", vec![0], vec![1]),
        ("z > x", vec![2], vec![0]),
        ("y < y", vec![1], vec![1]),
        ("lt z y", vec![2], vec![1]),
        ("by lt x z", vec![0], vec![2]),
        ("lt (if true: x else: y) z", vec![0, 1], vec![2]),
        ("\n    my unused=lt x z\n    42", vec![0], vec![2]),
    ] {
        for decl in [
            format!("my compare_later x y z={body}"),
            format!("my f (b:bool) x y z={body}\nmy compare_later=f false"),
        ] {
            let src = format!("my lt x y=x<y\nmy by cmp x y=cmp x y\n{decl}\ncompare_later 2 3 4");
            REPORTS.set(Some(Vec::new()));
            p.inspect_script(src.clone().into())
                .unwrap_or_else(|e| panic!("{src}: {e:?}"));
            let samples = REPORTS.take().unwrap();
            assert!(!samples.is_empty(), "{src}");
            for ids in samples {
                let mut all: Vec<usize> = left.iter().chain(&right).copied().collect();
                all.sort_unstable();
                all.dedup();
                assert_eq!(ids, all, "{src}");
                writeln!(
                    text,
                    "example : check {left:?} {right:?} {ids:?} = true := by decide +kernel"
                )
                .unwrap();
                count += 1;
            }
        }
    }
    assert!(count >= 14);
    if let Ok(path) = std::env::var("YULANG_ORDER_INPUTS") {
        text.push_str(
            "example : check [0] [1] [0] = false := by decide +kernel
example : check [0] [1] [1] = false := by decide +kernel
example : check [0] [1] [0,1,2] = false := by decide +kernel
example : check [0,1] [2] [0,2] = false := by decide +kernel
",
        );
        std::fs::write(path, text).unwrap();
    }
}
