//! Dispatch through dense indices. Depth is restored on return so that
//! sibling calls receive independent budgets, as in UnionFlow.drive.
use super::{Executable, Instruction as I, Op, Program, Value, image::SWITCH};
use crate::{effect, fatal::Exit};

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Value(Value),
    Timeout,
}

impl Program {
    pub fn run(&self, entry: usize, v: Value, depth: usize) -> Option<Exit<Outcome>> {
        self.executable.run(entry, v, depth)
    }
}

impl Executable {
    /// A missing entry or an incompatible external argument is rejected
    /// before execution. Abort terminates the whole stack without unwinding
    /// into a Yulang continuation.
    pub fn run(&self, entry: usize, v: Value, mut depth: usize) -> Option<Exit<Outcome>> {
        let mut body = self.0.bodies.get(entry)?;
        let mut active = body.entries[v.kind() as usize].as_ref()?;
        if depth == 0 {
            return Some(Exit::Return(Outcome::Timeout));
        }
        let mut stack = vec![v];
        let mut frames = Vec::new();
        let (mut pc, mut base) = (0, 0);
        loop {
            let instr = &body.code[pc];
            pc += 1;
            match instr {
                I::Push(v) => stack.push(v.clone()),
                I::Action(action) => match action.code.run(action.fuel) {
                    effect::Outcome::Returned(effect::Value::Int(i)) => {
                        stack.push(Value::Num(i.into()))
                    }
                    effect::Outcome::Returned(effect::Value::Bit(b)) => stack.push(Value::Bit(b)),
                    effect::Outcome::Timeout => return Some(Exit::Return(Outcome::Timeout)),
                    _ => return None,
                },
                I::Load(i) => stack.push(stack[base + i].clone()),
                I::Invoke(slot) => {
                    if depth == 1 {
                        return Some(Exit::Return(Outcome::Timeout));
                    }
                    frames.push((body, active, pc, base));
                    base = stack.len() - 1;
                    let address = active.calls[*slot];
                    body = &self.0.bodies[address / 4];
                    let tag = match address % 4 {
                        SWITCH => stack[base].kind() as usize,
                        direct => direct,
                    };
                    active = body.entries[tag].as_ref()?;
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
                    (body, active, pc, base) = frame;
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
