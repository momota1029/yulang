use super::*;
use crate::fatal::Exit;
use crate::recursive::branch::{Expr, Function, Outcome, Value, vm::word::Machine};
use std::sync::Arc;

#[test]
fn check_jump_pair_reads_first_operand_from_original_stack_slot() {
    let num = |n: i32| Value::Num(n.into());
    let constant = || {
        Program::compile(vec![Function {
            bindings: vec![],
            body: Expr::Literal(num(0)),
        }])
        .unwrap()
    };
    // Both [Pair, Return] and the normal command loop must agree
    // with the general VM on an image accepted by Image::link.
    for suffix in [false, true] {
        let mut image = constant().into_image();
        let mut code = vec![I::Push(num(7)), I::Load(1), I::Op(Op::Add)];
        let expected = if suffix {
            code.extend([I::Push(num(1)), I::Op(Op::Add)]);
            15
        } else {
            14
        };
        code.push(I::Return);
        Arc::get_mut(&mut image.bodies[0]).unwrap().code = code;
        let exe = image.link().unwrap();
        assert_eq!(
            exe.run(0, Value::Bit(false), 1),
            Some(Exit::Return(Outcome::Value(num(expected))))
        );
        let mut program = constant();
        program.executable = exe;
        let plan = WordPlan::prepare(&program, &[]).unwrap();
        assert!(matches!(plan.bodies[0].first(), Some(Cmd::Pair(..))));
        let mut machine = Machine {
            plan: &plan,
            image: program.image(),
            cells: Vec::new(),
            stack: Vec::new(),
            frames: Vec::new(),
        };
        assert!(matches!(machine.eval(0,1), Ok(Word::Small(n)) if n == i64::from(expected)));
    }
}
