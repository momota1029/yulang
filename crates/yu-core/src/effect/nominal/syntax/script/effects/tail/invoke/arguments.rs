//! ReturnedArguments.Replay.sound. For scalar and tuple arguments the
//! caller stages one fresh cell per leaf in order of destination. Read
//! the expected destinations from the private bindings of the body, then
//! compare them to the actual Invoke inside its completed Enter window.
use super::*;
use std::{cell::RefCell, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<Vec<Report>>> = const { RefCell::new(None) };
}

#[derive(Debug)]
struct Report {
    widths: Vec<usize>,
    used: usize,
    first: usize,
    limit: usize,
    target: (usize, usize),
    fields: Vec<Vec<(usize, usize)>>,
    plan: Vec<(usize, usize)>,
}

fn leaves(initial: &Data) -> Vec<usize> {
    match initial {
        Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _) => vec![i - 1],
        Data::Pending(i) | Data::Sequence(i) => vec![*i],
        Data::Tuple(xs) => xs.iter().flat_map(leaves).collect(),
        _ => panic!("expected scalar and tuple parameters"),
    }
}

pub(super) fn observe(d: &Driver<'_>, frame: &Loop) {
    let Target::Returned {
        root,
        unit,
        product,
    } = &frame.target
    else {
        return;
    };
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        let Step::Handler(step) = &d.steps[frame.entry - 1] else {
            panic!()
        };
        let Control::Enter(code) = step.as_ref() else {
            panic!()
        };
        let used = d.effects.returns.arity(*root);
        let groups = match product.as_deref() {
            Some(Data::Tuple(args)) if used > 1 => args.iter().map(leaves).collect::<Vec<_>>(),
            Some(arg) => vec![leaves(arg)],
            None if *unit => vec![vec![]],
            None => vec![vec![frame.first + 1]],
        };
        assert_eq!(groups.len(), used);
        let mut order: Vec<_> = groups.iter().flatten().copied().collect();
        order.sort_unstable();
        for call in &frame.returns {
            let Step::Handler(step) = &d.steps[call.pc] else {
                panic!()
            };
            let Control::Invoke(op) = step.as_ref() else {
                panic!()
            };
            assert_eq!(op.owner, frame.entry - 1);
            let (from, start) = call.arguments.unwrap();
            let fields = groups
                .iter()
                .map(|group| {
                    group
                        .iter()
                        .map(|&dst| (dst, start + order.binary_search(&dst).unwrap()))
                        .collect()
                })
                .collect();
            reports.push(Report {
                widths: d.effects.closures[root]
                    .iter()
                    .map(|a| bindings::values::returned_width(&a.body))
                    .collect(),
                used,
                first: code.first,
                limit: code.limit,
                target: (frame.first, from),
                fields,
                plan: op.args.clone(),
            });
        }
    });
}

#[test]
fn check_returned_arguments() {
    let lib = Prelude::standard().unwrap();
    let mut text =
        String::from("import Yulang.ReturnedArguments\nopen Yulang.ReturnedArguments.Replay\n");
    let mut altered = false;
    for (base, step, call) in [
        (r"\x -> x+1", r"\x -> lower x", "f 3 4"),
        (r"\x -> \y -> (x,y)", r"\x y -> lower y x", "f 3 4 7"),
        (
            r"\x y z -> x+y-z",
            r"\x y z -> lower z x y",
            "my g=f 3 1\ng 4 7",
        ),
        (r"\x y -> x.0+y.1", r"\x y -> lower y x", "f 3 (4,5) (7,9)"),
        (
            r"\x y -> x-y",
            r"\x y -> (lower x y)+(lower y x)",
            "f 3 7 4",
        ),
    ] {
        let src = format!(
            "my f (n:int)=\n    if n==0: ({base})\n    else:\n        my lower=f(n-1)\n        {step}\n{call}"
        );
        REPORTS.set(Some(Vec::new()));
        lib.compile_script(src.clone().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let reports = REPORTS.take().unwrap();
        assert!(!reports.is_empty(), "{src}");
        for Report {
            widths,
            used,
            first,
            limit,
            target,
            fields,
            plan,
        } in reports
        {
            writeln!(text,"example : check {widths:?} {used} {first} {limit} {target:?} {fields:?} {plan:?} = true := by decide +kernel").unwrap();
            if !altered && used > 1 {
                let n = used - 1;
                writeln!(text,"example : check {widths:?} {n} {first} {limit} {target:?} {fields:?} {plan:?} = false := by decide +kernel").unwrap();
                writeln!(text,"example : check {widths:?} {used} {first} {first} {target:?} {fields:?} {plan:?} = false := by decide +kernel").unwrap();
                writeln!(text,"example : check {widths:?} {used} {first} {limit} {target:?} {fields:?} {:?} = false := by decide +kernel",&plan[1..]).unwrap();
                let mut wrong = plan.clone();
                wrong[1].1 = plan[2].1;
                writeln!(text,"example : check {widths:?} {used} {first} {limit} {target:?} {fields:?} {wrong:?} = false := by decide +kernel").unwrap();
                altered = true;
            }
        }
    }
    assert!(altered);
    if let Ok(path) = std::env::var("YULANG_RETURNED_ARGUMENTS") {
        std::fs::write(path, text).unwrap();
    }
}
