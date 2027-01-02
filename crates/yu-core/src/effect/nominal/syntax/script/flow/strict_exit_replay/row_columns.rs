//! Replay the row registers actually emitted for nested arrays on a lexical exit.
use super::*;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    for (literal, expected, rows) in [
        ("[[n]]", "[[2]]", 1),
        ("[[n], [3, 4]]", "[[2], [3, 4]]", 2),
        ("[[n], [3, 4], [5]]", "[[2], [3, 4], [5]]", 3),
    ] {
        WITNESSES.set(Some(Vec::new()));
        let src = format!("my n = 2 + 0\nsub:\n    say 8\n    (return ({literal}), {{say 99; 9}})");
        let script = prelude.compile_script(src.into()).unwrap();
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 256).unwrap(), [expected]);
        assert_eq!(out, b"8\n");
        let mut traces = WITNESSES.take().unwrap();
        assert_eq!(traces.len(), 1);
        let mut trace = traces.pop().unwrap();
        trace.prepared = script
            .steps
            .read()
            .iter()
            .map(|op| Op::observe(op, &script.publish, true))
            .collect();
        trace.emit(proof, true);
        let positions = (trace.entry..trace.leave)
            .filter(|&pc| matches!(trace.original[pc], Op::RowColumn(..)))
            .collect::<Vec<_>>();
        assert_eq!(positions.len(), if rows == 1 { 1 } else { 2 });
        for (i, &pc) in positions.iter().enumerate() {
            let Op::RowColumn(kind, to, inputs) = &trace.original[pc] else {
                unreachable!()
            };
            assert_eq!(
                *kind,
                if i == 0 {
                    "lengths"
                } else if rows == 2 {
                    "append"
                } else {
                    "concat"
                }
            );
            assert_eq!(inputs.len(), rows);
            assert!(
                matches!(&trace.prepared[pc], Op::RowColumn(k,d,s) if k == kind && d == to && s == inputs)
            );
            let altered = |op: Op, both: bool| {
                let mut invalid = trace.clone();
                invalid.prepared[pc] = op.clone();
                if both {
                    invalid.original[pc] = op;
                }
                invalid
            };
            altered(Op::RowColumn(kind, to + 1, inputs.clone()), false).emit(proof, false);
            // Matching an empty operand list in both tapes is still invalid.
            altered(Op::RowColumn(kind, *to, vec![]), true).emit(proof, false);
            let mut wrong = inputs.clone();
            wrong[0] = *to;
            altered(Op::RowColumn(kind, *to, wrong), true).emit(proof, false);
            if rows > 1 {
                let mut reordered = inputs.clone();
                assert_ne!(reordered[0], reordered[1]);
                reordered.swap(0, 1);
                // Even a matching rewrite of the payload in both tapes must
                // still agree with the separately observed sizes operation.
                altered(Op::RowColumn(kind, *to, reordered), i != 0).emit(proof, false);
            }
            if i != 0 {
                let other = if *kind == "append" {
                    "concat"
                } else {
                    "append"
                };
                altered(Op::RowColumn(other, *to, inputs.clone()), true).emit(proof, false);
            }
        }
    }
    // Both arms own a jump to this sub. At least one live row writer must
    // participate in Cut.check, independently of the single-exit checker.
    CUTS.set(Some(Vec::new()));
    let script = prelude.compile_script(
        "my n = 2 + 0\nsub:\n    ((if n == 2: return ([[n], [3]]) else: return ([[4]])), {say 99; 9})".into()
    ).unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 256).unwrap(), ["[[2], [3]]"]);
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
        .find(|&&pc| matches!(cut.code.original[pc], Op::RowColumn("append", ..)))
        .unwrap();
    cut.code.prepared[pc] = Op::Advance;
    cut.emit(proof, false);
}
