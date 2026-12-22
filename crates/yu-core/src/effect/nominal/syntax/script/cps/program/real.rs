//! A bounded, straight-line projection of a checked numeric entry.
//! Number the results once, including the results of inlined calls.
//! An entry that needs more space keeps the general word interpreter.
use super::*;

#[derive(Debug)]
pub(super) struct Plan {
    ops: Box<[Op]>,
    pub outputs: Box<[u8]>,
    pub tuple: bool,
    pub calls: usize,
    pub tails: usize,
}

#[derive(Debug, Clone, Copy)]
enum Op {
    Literal(u64),
    Binary(Arithmetic, u8, u8),
}

// One 256-byte working area shared by all scalar entries. The
// elaboration budget also bounds nested chains of identity calls.
pub(super) type Slots = [u64; 32];

impl Plan {
    pub(super) fn get<'a>(p: &Program, f: &'a Function) -> Option<&'a Self> {
        f.real
            .get_or_init(|| Builder::new(p, f).lower(f).map(Box::new))
            .as_deref()
    }

    pub(super) fn evaluate(&self, values: &mut Slots, arity: usize) {
        for (i, &op) in self.ops.iter().enumerate() {
            let bits = match op {
                Op::Literal(bits) => bits,
                Op::Binary(op, x, y) => {
                    let a = f64::from_bits(values[x as usize]);
                    let b = f64::from_bits(values[y as usize]);
                    let Value::Float(bits) = op.real(a, b) else {
                        unreachable!("arithmetic result")
                    };
                    bits
                }
            };
            values[arity + i] = bits;
        }
    }
}

#[derive(Clone, Copy)]
enum Name {
    Value(u8),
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

struct Builder<'a> {
    p: &'a Program,
    ops: Vec<Op>,
    arity: usize,
    locals: Vec<Name>,
    captures: Vec<Name>,
    base: usize,
    stack: Vec<(usize, usize)>,
    calls: usize,
    tails: usize,
}

impl<'a> Builder<'a> {
    fn new(p: &'a Program, f: &Function) -> Self {
        let locals = std::iter::once(Name::Empty)
            .chain((0..f.arity).map(|i| Name::Value(i as u8)))
            .collect();
        Self {
            p,
            ops: Vec::new(),
            arity: f.arity,
            locals,
            captures: Vec::new(),
            base: 0,
            stack: Vec::new(),
            calls: 0,
            tails: 0,
        }
    }

    fn record(&mut self, op: Op) -> Option<Name> {
        let dst = self.arity + self.ops.len();
        if dst >= Slots::default().len() {
            return None;
        }
        self.ops.push(op);
        Some(Name::Value(dst as u8))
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
                self.record(Op::Literal(bits))
            }
            Src::Unit => Some(Name::Empty),
            _ => None,
        }
    }

    fn lower(mut self, f: &Function) -> Option<Plan> {
        let mut pc = f.pc;
        for _ in 0..4 * Slots::default().len() {
            let (dst, name) = match self.p.code[pc] {
                Instr::Jump(to) if to > pc => {
                    pc = to;
                    continue;
                }
                Instr::Copy(dst, x) => (dst, self.read(x)?),
                Instr::Binary(
                    dst,
                    op @ (Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul | Arithmetic::Div),
                    x,
                    y,
                ) => {
                    let a = self.read(x)?.index()?;
                    let b = self.read(y)?.index()?;
                    (dst, self.record(Op::Binary(op, a, b))?)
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
                    self.calls += 1;
                    self.tails += usize::from(tail);
                    self.base += dest as usize;
                    self.locals.truncate(self.base);
                    self.locals.push(env);
                    self.locals.extend_from_slice(&actuals[..target.arity]);
                    pc = target.pc;
                    continue;
                }
                Instr::Return(x) => {
                    let result = self.read(x)?.index()?;
                    let Some((parent, next)) = self.stack.pop() else {
                        return self.finish(false, Box::new([result]));
                    };
                    self.locals.truncate(self.base);
                    self.locals.push(Name::Value(result));
                    self.base = parent;
                    pc = next;
                    continue;
                }
                Instr::Build(_, product) if self.stack.is_empty() => {
                    let Product::Tuple(fields) = self.p.products[product as usize] else {
                        return None;
                    };
                    let mut out = Vec::with_capacity(fields.count as usize);
                    for &src in fields.slice(self.p) {
                        out.push(self.read(src)?.index()?);
                    }
                    return self.finish(true, out.into_boxed_slice());
                }
                _ => return None,
            };
            self.locals.truncate(self.base + dst as usize);
            self.locals.push(name);
            pc += 1;
        }
        None
    }

    fn finish(self, tuple: bool, outputs: Box<[u8]>) -> Option<Plan> {
        if self.ops.is_empty() {
            return None;
        }
        Some(Plan {
            ops: self.ops.into_boxed_slice(),
            outputs,
            tuple,
            calls: self.calls,
            tails: self.tails,
        })
    }
}
