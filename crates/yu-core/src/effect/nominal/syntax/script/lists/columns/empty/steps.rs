//! Replay the source writer, the selected step layout and the lengths
//! actually packed for an empty fold. A parent of empty rows is
//! intentionally not considered an empty input here.
use super::*;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Report = (bool, String, Vec<usize>);

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

impl Driver<'_> {
    pub(in super::super::super::super) fn observe_empty_step(
        &self,
        source: &Data,
        output: &Data,
        start: usize,
    ) {
        REPORTS.with_borrow_mut(|rs| {
            let Some(rs) = rs else { return };
            let (Data::Sequence(slot), Data::Columns(cols)) = (source, output) else {
                unreachable!()
            };
            let Some(shape) = packets::layout(&cols.shape) else {
                return;
            };
            let mut lengths = Vec::new();
            for step in &self.steps[start..] {
                if let Step::List(inst) = step
                    && let ListOp::Pack(values) = &inst.op
                {
                    assert_eq!(cols[lengths.len()], inst.to);
                    lengths.push(values.len());
                }
            }
            assert_eq!(lengths.len(), cols.len());
            rs.insert((
                matches!(self.list_writer(*slot), Some(Writer::Empty)),
                shape,
                lengths,
            ));
        });
    }
}

#[test]
fn check_empty_columns() {
    let lib = Prelude::standard().unwrap();
    let mut all = BTreeSet::new();
    for src in [
        r"[].map (\r -> [..r])",
        r"my copy r=r.map (\x -> [..x])
[].map copy",
        r"my copy r=(r.0,r.1)
[].map copy",
        r"my copy r = case r:
    nil -> 0
    just (x,y) -> x+y
[].map copy",
        r"my copy r=(r.0,[..r.1])
[].map copy",
        r"my copy r = r.map (\v -> v.map (\n -> [n.0]))
[].map copy",
    ] {
        REPORTS.set(Some(BTreeSet::new()));
        let program = lib.compile_script(src.into()).unwrap();
        let reports = REPORTS.take().unwrap();
        assert!(!reports.is_empty(), "{src}");
        all.extend(reports);
        assert_eq!(program.run(&mut Vec::new(), 512).unwrap(), ["[]"]);
    }
    let mut output = String::from("import Yulang.EmptyColumns\nopen Yulang.EmptyColumns.Replay\n");
    for (index, (eligible, shape, slots)) in all.into_iter().enumerate() {
        assert!(eligible);
        assert!(!slots.is_empty());
        writeln!(
            output,
            "example : check {eligible} {shape} {slots:?} = true := by decide +kernel"
        )
        .unwrap();
        if index == 0 {
            let mut changed = slots.clone();
            changed[0] = 1;
            for args in [
                format!("false {shape} {slots:?}"),
                format!("true {shape} []"),
                format!("true {shape} {changed:?}"),
            ] {
                writeln!(
                    output,
                    "example : check {args} = false := by decide +kernel"
                )
                .unwrap();
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_EMPTY_COLUMNS") {
        std::fs::write(path, output).unwrap();
    }
}
