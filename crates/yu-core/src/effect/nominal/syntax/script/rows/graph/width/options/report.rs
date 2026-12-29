//! OptionInputs.Replay.all_depths. Observe both the surviving
//! requirements and any new upper bound on the original argument.
use super::*;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Report {
    shallow: usize,
    deep: usize,
    top: bool,
    kept: usize,
    bottom: bool,
}

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

pub(super) fn observe(
    g: &Graph,
    labels: &[Option<Demand>],
    from: Id,
    end: Id,
    pair: (usize, usize),
    top: bool,
    start: usize,
) {
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        let mut targets = BTreeSet::new();
        for (index, &(source, mut target)) in g.pending.iter().enumerate() {
            if source != from {
                continue;
            }
            if index < start {
                if let Some(Demand::One { end: sink, depth }) =
                    labels.get(target).copied().flatten()
                    && sink == end
                {
                    targets.insert((depth, false));
                }
            } else {
                let mut depth = 0;
                while let Some(inner) = g.option_payload(target) {
                    depth += 1;
                    assert!(depth <= g.ports.len());
                    target = inner;
                }
                targets.insert((depth, g.ports[target].upper == Some(Bound::NEVER)));
            }
        }
        assert_eq!(targets.len(), 1, "remaining bounds: {targets:?}");
        let (kept, bottom) = targets.pop_first().unwrap();
        reports.insert(Report {
            shallow: pair.0,
            deep: pair.1,
            top,
            kept,
            bottom,
        });
    });
}

#[test]
fn check_option_inputs() {
    let lib = Prelude::standard().unwrap();
    let mut all = BTreeSet::new();
    for (tail, depth, terms) in [
        ("int", 2, "[x]+[just x]"),
        ("(int,int)", 3, "[just (just x)]+[x]+[just x]"),
        ("(list int)", 4, "[x]+[just x]"),
        ("any", 2, "[just x]+[x]"),
        ("any", 4, "[x]+[just (just x)]+[just x]"),
    ] {
        let ty = format!("{}{}{}", "(opt ".repeat(depth), tail, ")".repeat(depth));
        let src = format!("my f a x=a+{terms}\nmy xs:list {ty}=[]\npub g=f xs\ng nil");
        REPORTS.set(Some(BTreeSet::new()));
        let (prog, _) = lib
            .inspect_script(src.as_str().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let reports = REPORTS.take().unwrap();
        assert!(!reports.is_empty(), "{src}");
        assert!(
            reports
                .iter()
                .any(|r| r.top == (tail == "any") && r.deep == depth),
            "{src}: {reports:?}"
        );
        prog.run(&mut Vec::new(), 512).unwrap();
        all.extend(reports);
    }
    let mut output = String::from("import Yulang.OptionInputs\nopen Yulang.OptionInputs.Replay\n");
    for (index, r) in all.into_iter().enumerate() {
        let Report {
            shallow,
            deep,
            top,
            kept,
            bottom,
        } = r;
        let args = format!("{shallow} {deep} {top}");
        writeln!(
            output,
            "example : check {args} {kept} {bottom} = true := by decide +kernel"
        )
        .unwrap();
        if index == 0 {
            for bad in [
                format!("{args} 0 {bottom}"),
                format!("{args} {kept} {}", !bottom),
                format!("{deep} {shallow} {top} {kept} {bottom}"),
            ] {
                writeln!(output, "example : check {bad} = false := by decide +kernel").unwrap();
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_OPTION_INPUTS") {
        std::fs::write(path, output).unwrap();
    }
}
