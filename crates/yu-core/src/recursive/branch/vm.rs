//! Dispatch through dense indices. Depth is restored on return so that
//! sibling calls receive independent budgets, as in UnionFlow.drive.
use super::{Executable, Instruction as I, Program, Value, image::SWITCH};
use crate::{effect, effect::nominal::Key, fatal::Exit};

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Value(Value),
    Tagged {
        key: Key,
        name: String,
        payload: Option<Value>,
    },
    Timeout,
}

// Tagging changes a slot in place. The payload does not need a heap box.
#[derive(Clone)]
struct Slot {
    tag: Option<Key>,
    value: Value,
}

impl Slot {
    fn scalar(value: Value) -> Self {
        Self { tag: None, value }
    }
}

impl Program {
    #[cfg(feature = "syntax")]
    pub(crate) fn run_script(
        &self,
        depth: usize,
        mut publish: impl FnMut(usize, &Value) -> Option<()>,
    ) -> Option<Exit<Outcome>> {
        self.executable
            .observe(0, Value::Bit(false), depth, |slot, tag, value| {
                if tag.is_some() {
                    return None;
                }
                publish(slot, value)
            })
    }

    pub fn run(&self, entry: usize, v: Value, depth: usize) -> Option<Exit<Outcome>> {
        self.executable.run(entry, v, depth)
    }
}

impl Executable {
    /// A missing entry or an incompatible external argument is rejected
    /// before execution. Abort terminates the whole stack without unwinding
    /// into a Yulang continuation.
    pub fn run(&self, entry: usize, v: Value, depth: usize) -> Option<Exit<Outcome>> {
        self.observe(entry, v, depth, |_, _, _| Some(()))
    }

    /// See UnionScript.trace. A slot becomes visible only at outermost return,
    /// before any later initializer or the public entry can abort.
    fn observe(
        &self,
        entry: usize,
        v: Value,
        mut depth: usize,
        mut publish: impl FnMut(usize, Option<Key>, &Value) -> Option<()>,
    ) -> Option<Exit<Outcome>> {
        let first = self.0.public();
        let main = self.0.bodies[..first].get(entry)?;
        let main_entry = main.entries[v.kind() as usize].as_ref()?;
        if depth == 0 {
            return Some(Exit::Return(Outcome::Timeout));
        }
        // The completed initializers form an immutable stack prefix.
        // Reuse the same operand and return stacks for the entire run.
        let mut stack = Vec::with_capacity(self.0.initializers + 1);
        let mut input = Some(v);
        let (mut body, mut active) = if self.0.initializers > 0 {
            stack.push(Slot::scalar(Value::Bit(false)));
            let init = &self.0.bodies[first];
            (init, init.entries[super::Base::Bool as usize].as_ref()?)
        } else {
            stack.push(Slot::scalar(input.take()?));
            (main, main_entry)
        };
        let mut frames = Vec::new();
        let (mut pc, mut base) = (0, 0);
        loop {
            let instr = &body.code[pc];
            pc += 1;
            match instr {
                I::Push(v) => stack.push(Slot::scalar(v.clone())),
                I::Action(action) => match action.code.run(action.fuel) {
                    effect::Outcome::Returned(effect::Value::Int(i)) => {
                        stack.push(Slot::scalar(Value::Num(i.into())))
                    }
                    effect::Outcome::Returned(effect::Value::Bit(b)) => {
                        stack.push(Slot::scalar(Value::Bit(b)))
                    }
                    effect::Outcome::Timeout => return Some(Exit::Return(Outcome::Timeout)),
                    _ => return None,
                },
                I::Load(i) => stack.push(stack[base + i].clone()),
                I::Capture(i) => stack.push(stack[*i].clone()),
                I::Make { owner, tag } => {
                    stack.last_mut()?.tag = Some(Key {
                        owner: *owner,
                        tag: *tag,
                    });
                }
                I::Invoke(start) | I::Dispatch { start, .. } => {
                    let slot = if let I::Dispatch { owner, count, .. } = instr {
                        let key = stack.last_mut()?.tag.take()?;
                        if key.owner != *owner || key.tag >= *count {
                            return None;
                        }
                        start + key.tag
                    } else {
                        *start
                    };
                    if depth == 1 {
                        return Some(Exit::Return(Outcome::Timeout));
                    }
                    frames.push((body, active, pc, base));
                    base = stack.len() - 1;
                    let address = active.calls[slot];
                    body = &self.0.bodies[address / super::STRIDE];
                    let tag = match address % super::STRIDE {
                        SWITCH => stack[base].value.kind() as usize,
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
                        if input.is_some() {
                            publish(stack.len(), value.tag, &value.value)?;
                            stack.push(value);
                            base = stack.len();
                            pc = 0;
                            if base < self.0.initializers {
                                body = &self.0.bodies[first + base];
                                active = body.entries[super::Base::Bool as usize].as_ref()?;
                                stack.push(Slot::scalar(Value::Bit(false)));
                            } else {
                                (body, active) = (main, main_entry);
                                stack.push(Slot::scalar(input.take()?));
                            }
                            continue;
                        }
                        let result = if let Some(key) = value.tag {
                            let layout = self.0.layout(key.owner)?;
                            let (variant, port) = layout.variants.get(key.tag)?;
                            Outcome::Tagged {
                                key,
                                name: format!("{}::{variant}", layout.name),
                                payload: (*port != 0).then_some(value.value),
                            }
                        } else {
                            Outcome::Value(value.value)
                        };
                        return Some(Exit::Return(result));
                    };
                    stack.push(value);
                    (body, active, pc, base) = frame;
                    depth += 1;
                }
                I::JumpUnless(dest) => {
                    let Value::Bit(condition) = stack.pop()?.value else {
                        return None;
                    };
                    if !condition {
                        pc = *dest;
                    }
                }
                I::Jump(dest) => pc = *dest,
                I::Display => {
                    let value = stack.pop()?.value;
                    stack.push(Slot::scalar(match value {
                        Value::Text(_) => value,
                        _ => Value::Text(value.to_string().into()),
                    }));
                }
                I::Index(span) | I::CapturedIndex(span) => {
                    let Value::Num(i) = stack.pop()?.value else {
                        return None;
                    };
                    let elements = if matches!(instr, I::CapturedIndex(_)) {
                        span.slots(&stack[..base])?
                    } else {
                        span.slots(stack.get(base..)?)?
                    };
                    match crate::fatal::index(elements, &i) {
                        Exit::Return(slot) => stack.push(slot.clone()),
                        Exit::Abort(message) => return Some(Exit::Abort(message)),
                    }
                }
                I::Stop => {
                    let Value::Text(message) = stack.pop()?.value else {
                        return None;
                    };
                    return Some(Exit::Abort(message));
                }
                I::Cast(to) => {
                    let value = stack.pop()?.value.convert(*to)?;
                    stack.push(Slot::scalar(value));
                }
                I::Op(op) => {
                    let right = stack.pop()?.value;
                    let left = stack.pop()?.value;
                    match op.apply(left, right)? {
                        Exit::Return(value) => stack.push(Slot::scalar(value)),
                        Exit::Abort(message) => return Some(Exit::Abort(message)),
                    }
                }
            }
        }
    }
}
