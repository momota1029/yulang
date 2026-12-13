//! Dispatch through dense indices. Depth is restored on return so that
//! sibling calls receive independent budgets, as in UnionFlow.drive.
use super::{Instruction as I, Op, Program, Value};
use crate::fatal::Exit;

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Value(Value),
    Timeout,
}

impl Program {
    /// A missing entry or an incompatible external argument is rejected
    /// before execution. Abort terminates the whole stack without unwinding
    /// into a Yulang continuation.
    pub fn run(&self, entry: usize, v: Value, mut depth: usize) -> Option<Exit<Outcome>> {
        if !self.signature(entry)?.upper.contains(v.kind()) {
            return None;
        }
        if depth == 0 {
            return Some(Exit::Return(Outcome::Timeout));
        }
        let mut stack = vec![v];
        let mut frames = Vec::new();
        let (mut func, mut pc, mut base) = (entry, 0, 0);
        loop {
            let instr = &self.code[func][pc];
            pc += 1;
            match instr {
                I::Push(v) => stack.push(v.clone()),
                I::Load(i) => stack.push(stack[base + i].clone()),
                I::Invoke(target) => {
                    if depth == 1 {
                        return Some(Exit::Return(Outcome::Timeout));
                    }
                    frames.push((func, pc, base));
                    base = stack.len() - 1;
                    func = *target;
                    pc = 0;
                    depth -= 1;
                }
                I::Return => {
                    let value = stack.pop()?;
                    stack.truncate(base);
                    let Some(frame) = frames.pop() else {
                        return Some(Exit::Return(Outcome::Value(value)));
                    };
                    stack.push(value);
                    (func, pc, base) = frame;
                    depth += 1;
                }
                I::JumpUnless(dest) => {
                    let Value::Bit(condition) = stack.pop()? else {
                        return None;
                    };
                    if !condition {
                        pc = *dest;
                    }
                }
                I::Jump(dest) => pc = *dest,
                I::Display => {
                    let value = stack.pop()?;
                    stack.push(match value {
                        Value::Text(_) => value,
                        _ => Value::Text(value.to_string().into()),
                    });
                }
                I::Stop => {
                    let Value::Text(message) = stack.pop()? else {
                        return None;
                    };
                    return Some(Exit::Abort(message));
                }
                I::Op(op) => {
                    let right = stack.pop()?;
                    let left = stack.pop()?;
                    stack.push(match (op, left, right) {
                        (Op::Add, Value::Num(x), Value::Num(y)) => Value::Num(x + y),
                        (Op::Sub, Value::Num(x), Value::Num(y)) => Value::Num(x - y),
                        (Op::Eq, Value::Num(x), Value::Num(y)) => Value::Bit(x == y),
                        (Op::Append, Value::Text(a), Value::Text(b)) => {
                            let mut s = String::with_capacity(a.len() + b.len());
                            s.push_str(&a);
                            s.push_str(&b);
                            Value::Text(s.into())
                        }
                        _ => return None,
                    });
                }
            }
        }
    }
}
