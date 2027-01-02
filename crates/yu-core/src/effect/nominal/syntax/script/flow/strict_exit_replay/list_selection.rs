//! Replay the resolved list selection, including the VM's actual batch layout.
use super::*;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    for (n, one, four, stdout) in [
        (0, "[1]", "([1], [3], [5], [7])", "10\n"),
        (2, "[2, 3]", "([2, 3], [4], [6], [8])", "20\n"),
    ] {
        for (yes, no, expected, batch) in [
            ("[1]", "[2, 3]", one, false),
            (
                "([1], [3], [5], [7])",
                "([2, 3], [4], [6], [8])",
                four,
                true,
            ),
        ] {
            WITNESSES.set(Some(Vec::new()));
            let src = format!(
                "my n = {n} + 0\nsub:\n    (return (if n == 0: ({{say 10; {yes}}}) else: ({{say 20; {no}}})), {{say 99; 9}})"
            );
            let script = prelude
                .compile_script(src.clone().into())
                .unwrap_or_else(|e| panic!("{src}: {e:?}"));
            let mut out = Vec::new();
            assert_eq!(script.run(&mut out, 256).unwrap(), [expected]);
            assert_eq!(out, stdout.as_bytes());
            let mut traces = WITNESSES.take().unwrap();
            assert_eq!(traces.len(), 1);
            let mut trace = traces.pop().unwrap();
            trace.prepared = script
                .steps
                .read()
                .iter()
                .map(|op| Op::observe(op, &script.publish, true))
                .collect();
            let pc = (trace.entry..trace.leave)
                .find(|&pc| matches!(trace.original[pc], Op::ListSelect(..)))
                .expect("a concrete selection must lie before the return jump");
            trace.emit(proof, true);

            let Op::ListSelect(test, dst, yes, no) = trace.original[pc] else {
                unreachable!()
            };
            assert_ne!(yes, no);
            if batch {
                let Op::ListSelectBatch(condition, first, fields) = &trace.prepared[pc] else {
                    panic!("the source's four consecutive list lanes must be grouped");
                };
                assert_eq!((*condition, *first, fields.len()), (test, dst, 4));
                assert_eq!(fields[0], (no, yes));
                for (i, &(no, yes)) in fields.iter().enumerate() {
                    assert!(
                        matches!(trace.original[pc+i], Op::ListSelect(t, to, y, n) if (t,to,y,n)==(test,dst+i,yes,no))
                    );
                    if i != 0 {
                        assert!(
                            matches!(trace.prepared[pc+i], Op::ListSelect(t, to, y, n) if (t,to,y,n)==(test,dst+i,yes,no))
                        );
                    }
                }
                let mut swapped = trace.clone();
                let mut wrong_fields = fields.clone();
                wrong_fields[1] = (wrong_fields[1].1, wrong_fields[1].0);
                swapped.prepared[pc] = Op::ListSelectBatch(test, dst, wrong_fields);
                swapped.emit(proof, false);
                let mut wrong_extent = trace.clone();
                wrong_extent.prepared[pc] = Op::ListSelectBatch(test, dst, fields[..3].to_vec());
                wrong_extent.emit(proof, false);
                let mut changed_tail = trace.clone();
                changed_tail.prepared[pc + 1] =
                    Op::ListSelect(test, dst + 1, fields[1].0, fields[1].1);
                changed_tail.emit(proof, false);
            } else {
                assert!(
                    matches!(trace.prepared[pc], Op::ListSelect(t, to, y, n) if (t,to,y,n)==(test,dst,yes,no))
                );
                let mut wrong_condition = trace.clone();
                wrong_condition.prepared[pc] = Op::ListSelect(yes, dst, yes, no);
                assert_ne!(test, yes);
                wrong_condition.emit(proof, false);
                let mut wrong_order = trace.clone();
                wrong_order.prepared[pc] = Op::ListSelect(test, dst, no, yes);
                wrong_order.emit(proof, false);
                let mut cyclic = trace.clone();
                let cycle = Op::ListSelect(test, dst, dst, no);
                cyclic.original[pc] = cycle.clone();
                cyclic.prepared[pc] = cycle;
                cyclic.emit(proof, false);
            }
            let mut untyped_batch = trace.clone();
            untyped_batch.prepared[pc] = Op::Select(if batch { 4 } else { 1 });
            untyped_batch.emit(proof, false);
        }
    }

    CUTS.set(Some(Vec::new()));
    let script = prelude.compile_script(
        "my n = 0 + 0\nsub:\n    ((if n == 0: return (if n < 1: [1] else: [4]) else: return [2, 3]), {say 99; 9})".into(),
    ).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 256).unwrap(), ["[1]"]);
    assert!(out.is_empty());
    let mut cuts = CUTS.take().unwrap();
    assert_eq!(cuts.len(), 1);
    let mut cut = cuts.pop().unwrap();
    cut.code.prepared = script
        .steps
        .read()
        .iter()
        .map(|op| Op::observe(op, &script.publish, true))
        .collect();
    cut.emit(proof, true);
    let pc = *cut
        .live
        .iter()
        .find(|&&pc| matches!(cut.code.original[pc], Op::ListSelect(..)))
        .unwrap();
    cut.code.prepared[pc] = Op::Advance;
    cut.emit(proof, false);
}
