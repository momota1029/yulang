//! Reconstruct the dependency of each actual Set before the column
//! writers are updated. The Lean replay allows all other lengths to
//! vary independently, even those of the other lanes of this fold.
use super::*;
use std::{cell::RefCell, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<String>> = const { RefCell::new(None) };
}

fn write(d: &Driver<'_>, slot: usize, source: usize) -> String {
    let mut known = Vec::new();
    let mut input = |i: usize| {
        if i != slot && d.known_empty(i) {
            known.push(i);
        }
        i
    };
    let op = if source == slot || d.known_empty(source) {
        format!(".preserve {}", input(source))
    } else if let Some(Writer::Build(pc)) = d.list_writer(source)
        && let Step::List(inst) = &d.steps[pc]
    {
        match &inst.op {
            ListOp::Flatten(i)
            | ListOp::FieldPresence { source: i, .. }
            | ListOp::Half { source: i, .. }
            | ListOp::Trim { source: i, .. } => format!(".preserve {}", input(*i)),
            ListOp::Segment { values, window, .. }
                if !matches!(
                    window,
                    crate::recursive::branch::lists::RowWindow::Replace { .. }
                ) =>
            {
                format!(".preserve {}", input(*values))
            }
            ListOp::Append(a, b) => format!(".concat [{},{}]", input(*a), input(*b)),
            ListOp::Select { yes, no, .. } => format!(".select {} {}", input(*yes), input(*no)),
            ListOp::Concat(ids) => format!(
                ".concat {:?}",
                ids.iter().copied().map(input).collect::<Vec<_>>()
            ),
            _ => ".unknown".into(),
        }
    } else {
        ".unknown".into()
    };
    format!("⟨{known:?},{op}⟩")
}

pub(super) fn record(d: &Driver<'_>, cols: &Columns, start: usize, kept: &HashMap<usize, usize>) {
    REPORTS.with_borrow_mut(|sink| {
        let Some(text) = sink else {
            return;
        };
        for &slot in cols.iter() {
            let initial = d.empty_alias(slot).is_some();
            let writes = d.steps[start..]
                .iter()
                .filter_map(|step| match *step {
                    Step::Set { to, from } if to == slot => Some(write(d, slot, from)),
                    _ => None,
                })
                .collect::<Vec<_>>();
            writeln!(
                text,
                "example : check {slot} {initial} [{}] {} = true := by decide +kernel",
                writes.join(","),
                kept.contains_key(&slot)
            )
            .unwrap();
        }
    });
}

#[test]
fn check_vacant_columns() {
    let lib = Prelude::standard().unwrap();
    let mut report = String::from(
        "import Yulang.VacantColumns\nabbrev check := Yulang.VacantColumns.Replay.verify\n",
    );
    for src in [
        r"my xs=[1,2].map (\_ -> nil)
xs",
        r"my xs=[1,2].map (\i -> if i==1: nil else: just i)
xs",
        r"my xs=[1,2].fold [] (\out i -> out+[(nil,i)])
xs",
        r"my xs=[1,2].map (\i -> {a:nil,b:[i]})
xs",
    ] {
        REPORTS.set(Some(String::new()));
        lib.compile_script(src.into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let rows = REPORTS.take().unwrap();
        assert!(!rows.is_empty(), "{src}");
        report.push_str(&rows);
    }
    // Missing initial fact, dependency on a sibling, unproved arm,
    // and a false negative after two zero-preserving steps.
    for args in [
        "2 false [] true",
        "2 true [⟨[],.concat [2,3]⟩] true",
        "2 true [⟨[4],.select 3 4⟩] true",
        "2 true [⟨[1],.concat [2,1]⟩, ⟨[],.preserve 2⟩] false",
    ] {
        writeln!(
            report,
            "example : check {args} = false := by decide +kernel"
        )
        .unwrap();
    }
    if let Ok(path) = std::env::var("YULANG_VACANT_COLUMNS") {
        std::fs::write(path, report).unwrap();
    }
}
