// Run the general evaluator without the printer or the word machine.
use std::time::Instant;
use yu_core::{
    fatal::Exit,
    recursive::branch::{Expr, Function, Op, Outcome, Program, Value},
};

fn countdown(tail: bool) -> Program {
    let lit = |i: i32| Expr::Literal(Value::Num(i.into()));
    let binary = |op, x, y| Expr::Binary(op, Box::new(x), Box::new(y));
    let test = binary(Op::Greater, Expr::Read(0), lit(0));
    let pred = binary(Op::Sub, Expr::Read(0), lit(1));
    let call = Expr::Call(0, Box::new(pred));
    let yes = if tail {
        call
    } else {
        binary(Op::Add, call, lit(1))
    };
    Program::compile(vec![Function {
        bindings: vec![],
        body: Expr::Branch(Box::new(test), Box::new(yes), Box::new(lit(0))),
    }])
    .unwrap()
}

fn main() {
    let n = 100_000usize;
    let tail = std::env::args().nth(1).unwrap() == "tail";
    let p = countdown(tail);
    let start = Instant::now();
    let value = p.run(0, Value::Num(n.into()), n + 1);
    let elapsed = start.elapsed();
    let result = if tail { 0 } else { n };
    assert_eq!(
        value,
        Some(Exit::Return(Outcome::Value(Value::Num(result.into()))))
    );
    // The parent that launches this small executable can have a larger
    // RSS than the benchmark. Use the high-water mark of this image.
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let peak = status
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))
        .unwrap();
    println!(
        "{} {}",
        elapsed.as_nanos(),
        peak.split_whitespace().next().unwrap()
    );
}
