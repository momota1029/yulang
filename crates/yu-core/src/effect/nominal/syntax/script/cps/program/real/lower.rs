use super::*;
use smallvec::{SmallVec, smallvec};

pub(super) fn plan(p: &Program, f: &Function) -> Option<Plan> {
    let locals = std::iter::once(Name::Empty)
        .chain((0..f.arity).map(|i| Name::Value(i as u8)))
        .collect();
    Builder {
        p,
        ops: Vec::new(),
        next: f.arity,
        locals,
        captures: Vec::new(),
        base: 0,
        stack: Vec::new(),
        branches: Vec::new(),
    }
    .lower(f)
}

// Bound duplicated suffixes, nested identity calls, and the work
// spent trying an entry that will use the general word interpreter.
const LIMIT: usize = 128;

struct Builder<'a> {
    p: &'a Program,
    ops: Vec<Op>,
    next: usize,
    locals: Vec<Name>,
    captures: Vec<Name>,
    base: usize,
    stack: Vec<(usize, usize)>,
    branches: Vec<Branch>,
}

struct Output {
    tuple: bool,
    positions: SmallVec<[u8; 4]>,
}

struct Branch {
    depth: usize,
    patch: usize,
    arm: Arm,
}

enum Arm {
    First { saved: Vec<Name>, other: usize },
    Second(Output),
}

#[derive(Clone, Copy)]
enum Name {
    Value(u8),
    Test(u8),
    Environment(u32, Args),
    Width,
    Empty,
}

impl Name {
    fn index(self) -> Option<u8> {
        if let Self::Value(i) = self {
            Some(i)
        } else {
            None
        }
    }
}

impl Builder<'_> {
    fn slot(&mut self) -> Option<u8> {
        if self.next >= SLOTS {
            return None;
        }
        self.next += 1;
        Some((self.next - 1) as u8)
    }

    fn read(&mut self, x: Src) -> Option<Name> {
        match x {
            Src::Local(i) | Src::Take(i) if i != 0 => {
                self.locals.get(self.base + i as usize).copied()
            }
            Src::Up(i) => {
                let Name::Environment(_, up) = self.locals[self.base] else {
                    return None;
                };
                if i >= up.count {
                    return None;
                }
                self.captures.get(up.first as usize + i as usize).copied()
            }
            Src::Const(i) => {
                let Value::Float(bits) = self.p.constants[i as usize] else {
                    return None;
                };
                let dst = self.slot()?;
                self.ops.push(Op::Literal(dst, bits));
                Some(Name::Value(dst))
            }
            Src::Unit => Some(Name::Empty),
            Src::Minimum(_) => Some(Name::Width),
            _ => None,
        }
    }

    fn lower(mut self, f: &Function) -> Option<Plan> {
        let mut pc = f.pc;
        for _ in 0..LIMIT {
            let (dst, name) = match self.p.code[pc] {
                Instr::Jump(to) if to > pc => {
                    pc = to;
                    continue;
                }
                Instr::Copy(dst, x) => (dst, self.read(x)?),
                Instr::Unless(x, to) if to > pc => {
                    let Name::Test(cond) = self.read(x)? else {
                        return None;
                    };
                    self.branches.push(Branch {
                        depth: self.stack.len(),
                        patch: self.ops.len(),
                        arm: Arm::First {
                            saved: self.locals[self.base..].to_vec(),
                            other: to,
                        },
                    });
                    self.ops.push(Op::Unless(cond, 0));
                    pc += 1;
                    continue;
                }
                Instr::Binary(dst, op, x, y) => {
                    let a = self.read(x)?.index()?;
                    let b = self.read(y)?.index()?;
                    let pos = self.slot()?;
                    self.ops.push(Op::Binary(pos, op, a, b));
                    let name = match op {
                        Arithmetic::Less | Arithmetic::Eq | Arithmetic::Greater => Name::Test(pos),
                        Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul | Arithmetic::Div => {
                            Name::Value(pos)
                        }
                    };
                    (dst, name)
                }
                Instr::Cast(dst, x, id)
                    if matches!(self.p.conversions[id as usize], Shape::Number(Base::Float)) =>
                {
                    (dst, Name::Value(self.read(x)?.index()?))
                }
                Instr::Width(dst, id) => {
                    let rule = &self.p.widths[id as usize];
                    if rule.owner != Src::Local(0) {
                        return None;
                    }
                    for &x in rule.inputs.slice(self.p) {
                        self.read(x)?;
                    }
                    (dst, Name::Width)
                }
                Instr::Widen(dst, x, slot) if matches!(self.read(slot)?, Name::Width) => {
                    (dst, Name::Value(self.read(x)?.index()?))
                }
                Instr::Closure(dst, id, inputs) if self.p.functions[id as usize].numeric => {
                    if self.captures.len() + inputs.count as usize > LIMIT {
                        return None;
                    }
                    let first = u32::try_from(self.captures.len()).ok()?;
                    for &x in inputs.slice(self.p) {
                        let value = self.read(x)?;
                        self.captures.push(value);
                    }
                    (
                        dst,
                        Name::Environment(
                            id,
                            Args {
                                first,
                                count: inputs.count,
                            },
                        ),
                    )
                }
                Instr::Call {
                    dest,
                    function,
                    args,
                    tail,
                    edge: Edge::Ordinary,
                } => {
                    let env = match function {
                        Src::Function(id) => Name::Environment(id, Args::default()),
                        Src::Local(_) => self.read(function)?,
                        _ => return None,
                    };
                    let Name::Environment(id, _) = env else {
                        return None;
                    };
                    let target = &self.p.functions[id as usize];
                    if !target.numeric || target.arity != args.count as usize {
                        return None;
                    }
                    let mut actuals = [Name::Empty; 4];
                    for (i, &x) in args.slice(self.p).iter().enumerate() {
                        actuals[i] = Name::Value(self.read(x)?.index()?);
                    }
                    self.stack.push((self.base, pc + 1));
                    self.ops.push(Op::Call(tail));
                    self.base += dest as usize;
                    self.locals.truncate(self.base);
                    self.locals.push(env);
                    self.locals.extend_from_slice(&actuals[..target.arity]);
                    pc = target.pc;
                    continue;
                }
                op @ (Instr::Return(_) | Instr::Build(..)) => {
                    let result = match op {
                        Instr::Return(x) => Output {
                            tuple: false,
                            positions: smallvec![self.read(x)?.index()?],
                        },
                        Instr::Build(_, product) if self.stack.is_empty() => {
                            let Product::Tuple(fields) = self.p.products[product as usize] else {
                                return None;
                            };
                            if fields.count as usize > SLOTS {
                                return None;
                            }
                            let mut positions = SmallVec::new();
                            for &src in fields.slice(self.p) {
                                positions.push(self.read(src)?.index()?);
                            }
                            Output {
                                tuple: true,
                                positions,
                            }
                        }
                        _ => return None,
                    };
                    match self.leave(result)? {
                        Exit::Next(next) => {
                            pc = next;
                            continue;
                        }
                        Exit::Done(Output { tuple, positions }) => {
                            if self.ops.is_empty() {
                                return None;
                            }
                            return Some(Plan {
                                ops: self.ops.into_boxed_slice(),
                                outputs: positions.into_boxed_slice(),
                                tuple,
                            });
                        }
                    }
                }
                _ => return None,
            };
            self.locals.truncate(self.base + dst as usize);
            self.locals.push(name);
            pc += 1;
        }
        None
    }

    // Finish an arm, or an entire inlined call. A branch owns the
    // return of its own entry only, never a nested call's return.
    // Patching jumps after both exits keeps every edge forward.
    fn leave(&mut self, mut out: Output) -> Option<Exit> {
        while self
            .branches
            .last()
            .is_some_and(|b| b.depth == self.stack.len())
        {
            let Branch { depth, patch, arm } = self.branches.pop()?;
            match arm {
                Arm::First { saved, other } => {
                    // The common slots are disjoint from both arms,
                    // even if the result swaps or repeats operands.
                    for pos in &mut out.positions {
                        let dst = self.slot()?;
                        self.ops.push(Op::Copy(dst, *pos));
                        *pos = dst;
                    }
                    let end = self.ops.len();
                    self.ops.push(Op::Jump(0));
                    let to = u16::try_from(self.ops.len()).ok()?;
                    let Op::Unless(_, target) = &mut self.ops[patch] else {
                        return None;
                    };
                    *target = to;
                    self.branches.push(Branch {
                        depth,
                        patch: end,
                        arm: Arm::Second(out),
                    });
                    self.locals.truncate(self.base);
                    self.locals.extend(saved);
                    return Some(Exit::Next(other));
                }
                Arm::Second(common) => {
                    if common.tuple != out.tuple || common.positions.len() != out.positions.len() {
                        return None;
                    }
                    for (&dst, &src) in common.positions.iter().zip(&out.positions) {
                        self.ops.push(Op::Copy(dst, src));
                    }
                    self.ops[patch] = Op::Jump(u16::try_from(self.ops.len()).ok()?);
                    out = common;
                }
            }
        }
        let Some((parent, next)) = self.stack.pop() else {
            return Some(Exit::Done(out));
        };
        self.locals.truncate(self.base);
        self.locals.push(Name::Value(out.positions[0]));
        self.base = parent;
        Some(Exit::Next(next))
    }
}

enum Exit {
    Next(usize),
    Done(Output),
}
