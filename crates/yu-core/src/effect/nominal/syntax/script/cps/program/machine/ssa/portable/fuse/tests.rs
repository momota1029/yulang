use super::super::*;
use Arithmetic::{Add, Eq, Greater, Less};
use Op::*;

fn template(ops: &[Op], mapped: &[Id]) -> Template {
    let mut body = Template::default();
    for &op in ops {
        let kind = match op {
            Binary(Eq | Less | Greater, ..) | Phi(..) | Not(_) => Kind::Bit,
            _ => Kind::Int,
        };
        body.plan.nodes.push(Node { op, kind });
    }
    body.plan.mapped.extend_from_slice(mapped);
    body
}

fn rows(body: &Template, output: &mut [i64]) {
    let len = output.len() / body.plan.mapped.len();
    assert!(matches!(
        run(body, 0, len, &mut Bindings::default(), output),
        Some(Outcome::Done)
    ));
}

#[test]
fn back_edge_reenters_the_compacted_conjunction() {
    let body = template(
        &[
            Index,
            Constant(0),
            Constant(1),
            Constant(3),
            Header(1),
            Parameter(0),
            Binary(Greater, 5, 1),
            If(6, 9),
            Binary(Less, 5, 3),
            Else(10),
            End,
            Phi(6, 8, 6),
            Repeat(11, true, 15),
            Binary(Add, 5, 2),
            Argument(13),
            Back(4),
        ],
        &[5],
    );
    let mut result = [0; 5];
    rows(&body, &mut result);
    assert_eq!(result, [0, 3, 3, 3, 4]);
    let code = &body.prepared.get().unwrap().as_ref().unwrap().code;
    assert!(code.iter().any(|(_, op)| matches!(op, Code::AndLess(..))));
}

#[test]
fn disjunction_selects_the_false_arm_and_keeps_the_first_test() {
    let body = template(
        &[
            Index,
            Constant(1),
            Constant(3),
            Binary(Eq, 0, 1),
            If(3, 5),
            Else(7),
            Binary(Eq, 0, 2),
            End,
            Phi(3, 3, 6),
        ],
        &[3, 8],
    );
    let mut result = [0; 8];
    rows(&body, &mut result);
    assert_eq!(result, [0, 0, 1, 1, 0, 0, 0, 1]);
    let code = &body.prepared.get().unwrap().as_ref().unwrap().code;
    assert!(matches!(code.as_slice(), [_, (_, Code::OrEq(..))]));
}

#[test]
fn second_join_parameter_can_still_read_the_arm_comparison() {
    let body = template(
        &[
            Index,
            Constant(1),
            Constant(2),
            Binary(Less, 0, 2),
            If(3, 6),
            Binary(Eq, 0, 1),
            Else(7),
            End,
            Phi(3, 5, 3),
            Constant(1),
            Phi(3, 5, 9),
        ],
        &[3, 8, 10],
    );
    let mut result = [0; 9];
    rows(&body, &mut result);
    assert_eq!(result, [1, 0, 0, 1, 1, 1, 0, 0, 1]);
    let code = &body.prepared.get().unwrap().as_ref().unwrap().code;
    assert!(matches!(code[0].1, Code::LessIf(..)));
}

#[test]
fn a_fused_break_keeps_the_install_count_and_skips_the_suffix() {
    let body = template(&[Index, Constant(2), Binary(Eq, 0, 1), BreakIf(2, 7)], &[2]);
    let mut result = [-1; 4];
    assert!(matches!(
        run(&body, 0, 4, &mut Bindings::default(), &mut result),
        Some(Outcome::Break {
            iter: 2,
            installs: 7
        })
    ));
    assert_eq!(result, [0, 0, -1, -1]);
}

#[test]
fn last_label_at_the_definition_limit_is_the_exit() {
    let mut ops = vec![Index, Constant(0), Binary(Eq, 0, 1), If(2, MAX_NODES - 2)];
    ops.resize(MAX_NODES - 2, Not(2));
    ops.extend([Else(MAX_NODES - 1), End]);
    let body = template(&ops, &[2]);
    let mut result = [-1; 2];
    rows(&body, &mut result);
    assert_eq!(result, [1, 0]);
    let code = &body.prepared.get().unwrap().as_ref().unwrap().code;
    assert!(matches!(code[0].1, Code::EqIf(_, _, end) if end as usize == code.len()));
}
