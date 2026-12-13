use super::super::{Expr, Function, Op};
use super::*;

fn countdown() -> Function {
    let zero = || Expr::Literal(Value::Num(0.into()));
    let cmp = || Expr::Binary(Op::Greater, Box::new(Expr::Read(0)), Box::new(zero()));
    let pred = Expr::Binary(
        Op::Sub,
        Box::new(Expr::Read(0)),
        Box::new(Expr::Literal(Value::Num(1.into()))),
    );
    let call = Expr::Call(0, Box::new(pred));
    // The call returns through two unconditional jumps.
    let inner = Expr::Branch(Box::new(cmp()), Box::new(call), Box::new(zero()));
    Function {
        bindings: vec![],
        body: Expr::Branch(Box::new(cmp()), Box::new(inner), Box::new(zero())),
    }
}

#[test]
fn tail_chain_retains_only_the_argument_and_existing_prefix() {
    let program = Program::compile(vec![countdown()]).unwrap();
    let exe = program.into_image().link().unwrap();
    let mut machine = Machine::default();
    machine.stack.push(Slot::scalar(Value::Bit(true)));
    let mut space = None;
    for n in [2, 100_000] {
        let input = Value::Num(n.into());
        let Exit::Return(Some(slot)) = machine.eval(&exe, 0, input, n + 1).unwrap() else {
            panic!("countdown failed")
        };
        assert_eq!(slot.take().unwrap().value, Value::Num(0.into()));
        assert_eq!(machine.stack.len(), 1);
        assert_eq!(machine.stack[0].atom().unwrap().value, Value::Bit(true));
        assert_eq!(machine.frames.capacity(), 0);
        assert_eq!(
            *space.get_or_insert(machine.stack.capacity()),
            machine.stack.capacity()
        );
    }
}

#[test]
fn siblings_recover_the_callers_logical_depth_after_a_tail_chain() {
    let child = Expr::Call(0, Box::new(Expr::Read(0)));
    let add = Function {
        bindings: vec![],
        body: Expr::Binary(Op::Add, Box::new(child.clone()), Box::new(child)),
    };
    let p = Program::compile(vec![countdown(), add]).unwrap();
    let run = |depth| p.run(1, Value::Num(12.into()), depth);
    assert_eq!(run(13), Some(Exit::Return(Outcome::Timeout)));
    assert_eq!(
        run(14),
        Some(Exit::Return(Outcome::Value(Value::Num(0.into()))))
    );
}
