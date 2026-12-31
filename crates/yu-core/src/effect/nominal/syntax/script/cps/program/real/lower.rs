use super::*;
use smallvec::{SmallVec, smallvec};

use value::V;
mod callbacks;
pub(in super::super) mod loops;
mod returns;
mod short;
pub(in super::super) mod traversal;
use returns::Exit;

pub(super) fn plan(p: &Program, f: &Function) -> Option<Plan> {
    Builder::new(p, f.arity, None, true).lower(f.pc)
}

pub(in super::super) fn specialize<const TRACE: bool>(
    p: &Program,
    f: &Function,
    up: &[V],
) -> Option<Guarded> {
    let mut builder = Builder::new(p, f.arity, Some(up), TRACE);
    let code = builder.lower(f.pc)?;
    if code.tuple {
        return None;
    }
    Some(Guarded {
        code,
        inputs: builder.inputs.into_boxed_slice(),
    })
}

// Bound duplicated suffixes, nested identity calls, and the work
// spent trying an entry that will use the general word interpreter.
const LIMIT: usize = 128;

struct Builder<'a> {
    p: &'a Program,
    // None builds the closed f64-only plan shared by a Program.
    // Some allows checked mixed operations and guarded capture paths.
    up: Option<&'a [V]>,
    traversal: Option<traversal::Context<'a>>,
    borrowed: Vec<&'a V>,
    inputs: Vec<inputs::Input>,
    count_calls: bool,
    check: Option<loops::Site>,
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
    test: u8,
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
    Partial(Args),
    Fields(Args),
    Prefix,
    Singleton(u8),
    Extended(u8),
    Borrowed(u8),
    Span(i32, u8),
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

impl<'a> Builder<'a> {
    fn new(p: &'a Program, arity: usize, up: Option<&'a [V]>, count_calls: bool) -> Self {
        let locals = std::iter::once(Name::Empty)
            .chain((0..arity).map(|i| Name::Value(i as u8)))
            .collect();
        Self::with_locals(p, arity, up, count_calls, locals)
    }

    fn with_locals(
        p: &'a Program,
        arity: usize,
        up: Option<&'a [V]>,
        count_calls: bool,
        locals: Vec<Name>,
    ) -> Self {
        Self {
            p,
            up,
            traversal: None,
            borrowed: Vec::new(),
            inputs: Vec::new(),
            count_calls,
            check: None,
            ops: Vec::new(),
            next: arity,
            locals,
            captures: Vec::new(),
            base: 0,
            stack: Vec::new(),
            branches: Vec::new(),
        }
    }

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
                if self.stack.is_empty() && self.check.is_some_and(|site| (i as usize) < site.first)
                {
                    return self.input(inputs::Path::Local(i));
                }
                self.locals.get(self.base + i as usize).copied()
            }
            Src::Up(i) => match self.locals[self.base] {
                Name::Environment(_, up) if i < up.count => {
                    self.captures.get(up.first as usize + i as usize).copied()
                }
                Name::Borrowed(parent) => self.input(inputs::Path::Captured(parent, i)),
                Name::Empty if self.base == 0 => self.input(inputs::Path::Up(i)),
                _ => None,
            },
            Src::Function(id) => Some(Name::Environment(id, Args::default())),
            Src::Global(i) if self.traversal.is_some() => self.input(inputs::Path::Global(i)),
            Src::Small(n) if self.up.is_some() => {
                let dst = self.slot()?;
                self.ops.push(Op::Integer(dst, n.into()));
                Some(Name::Value(dst))
            }
            Src::Bit(b) if self.up.is_some() => {
                let dst = self.slot()?;
                self.ops.push(Op::Bit(dst, b));
                Some(Name::Value(dst))
            }
            Src::Const(i) => {
                let dst = self.slot()?;
                let op = match &self.p.constants[i as usize] {
                    Value::Float(bits) => Op::Literal(dst, *bits),
                    Value::Num(n) if self.up.is_some() => Op::Integer(dst, i64::try_from(n).ok()?),
                    Value::Bit(b) if self.up.is_some() => Op::Bit(dst, *b),
                    _ => return None,
                };
                self.ops.push(op);
                Some(Name::Value(dst))
            }
            Src::Unit => Some(Name::Empty),
            Src::Minimum(_) if self.up.is_none() => Some(Name::Width),
            _ => None,
        }
    }

    fn lower(&mut self, mut pc: usize) -> Option<Plan> {
        for _ in 0..LIMIT {
            let op = *self.p.code.get(pc)?;
            if let Instr::Build(dst, product) = op
                && self.selecting()
            {
                let value = self.list_step(product)?;
                self.locals.truncate(self.base + dst as usize);
                self.locals.push(value);
                pc += 1;
                continue;
            }
            if let Instr::Build(dst, _) = op
                && !matches!(self.p.code.get(pc + 1), Some(Instr::Return(Src::Local(i))) if *i == dst)
            {
                return None;
            }
            if self.stack.is_empty()
                && let Some(site) = self.check
                && (pc >= site.end || matches!(op, Instr::Return(_) | Instr::Build(..)))
            {
                return None;
            }
            let (dst, name) = match op {
                Instr::Jump(to) if to > pc => {
                    pc = to;
                    continue;
                }
                Instr::Range(dst, Src::Small(lo), Src::Small(hi), inclusive)
                    if self.traversal.is_some() =>
                {
                    let width = i64::from(hi) - i64::from(lo) + i64::from(inclusive);
                    (dst, Name::Span(lo, u8::try_from(width).ok()?))
                }
                Instr::Reduce(fun, dst) if self.traversal.is_some() => {
                    pc = self.begin_reduction(pc, fun, dst)?;
                    continue;
                }
                Instr::Copy(dst, x) => (dst, self.read(x)?),
                Instr::Load(dst, r) if self.stack.is_empty() => (dst, self.load_cell(r)?),
                // An unused nullary tag can be left behind by a
                // guarded statement. No numeric consumer accepts it.
                Instr::Tag(dst, _, None) if self.check.is_some() && self.stack.is_empty() => {
                    (dst, Name::Empty)
                }
                Instr::Index(dst, x, i) => {
                    // Consume a projection only when it immediately
                    // replaces its input register. No row value escapes.
                    let field = match self.p.code.get(pc + 1) {
                        Some(&Instr::Project(out, Src::Local(src) | Src::Take(src), key))
                            if dst == out
                                && dst == src
                                && matches!(
                                    self.p.projections.get(key as usize),
                                    Some(Projection::Named(_) | Projection::Item(_))
                                ) =>
                        {
                            pc += 1;
                            Some(key)
                        }
                        _ => None,
                    };
                    (dst, self.column(x, i, field)?)
                }
                Instr::Unpack(dst, x, len) if self.traversal.is_some() => {
                    let Name::Fields(fields) = self.read(x)? else {
                        return None;
                    };
                    if fields.count != len {
                        return None;
                    }
                    self.locals.truncate(self.base + dst as usize);
                    let start = fields.first as usize;
                    self.locals
                        .extend_from_slice(&self.captures[start..start + len as usize]);
                    pc += 1;
                    continue;
                }
                Instr::Unless(x, to) if to > pc => {
                    let cond = match self.read(x)? {
                        Name::Test(i) => i,
                        Name::Value(i) if self.up.is_some() => i,
                        _ => return None,
                    };
                    // The short-circuit join may test the same value
                    // again. These are immutable plan positions, not
                    // source locals that can have been overwritten.
                    if let Some(outer) = self.branches.last()
                        && outer.test == cond
                    {
                        pc = if matches!(outer.arm, Arm::First { .. }) {
                            pc + 1
                        } else {
                            to
                        };
                        continue;
                    }
                    self.branches.push(Branch {
                        test: cond,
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
                    let (left, right) = (self.read(x)?, self.read(y)?);
                    if op == Arithmetic::Add
                        && let Some((slot, front)) = match (left, right) {
                            (Name::Prefix, Name::Singleton(x)) => Some((x, false)),
                            (Name::Singleton(x), Name::Prefix) => Some((x, true)),
                            _ => None,
                        }
                    {
                        let value = self.extend_list(slot, front)?;
                        self.locals.truncate(self.base + dst as usize);
                        self.locals.push(value);
                        pc += 1;
                        continue;
                    }
                    let (a, b) = (left.index()?, right.index()?);
                    let pos = self.slot()?;
                    self.ops.push(Op::Binary(pos, op, a, b));
                    let name = match op {
                        Arithmetic::Less | Arithmetic::Eq | Arithmetic::Greater
                            if self.up.is_none() =>
                        {
                            Name::Test(pos)
                        }
                        _ => Name::Value(pos),
                    };
                    (dst, name)
                }
                // Only a traversal outside a scalar activation may
                // bypass the depth check on a primitive forwarder.
                Instr::Primitive(dst, Builtin::Native(op), args, _) if self.traversal.is_some() => {
                    use crate::recursive::branch::primitive::Op as Native;
                    let args = args.slice(self.p);
                    let a = self.read(*args.first()?)?.index()?;
                    let b = match args {
                        [_] => a,
                        &[_, y] => self.read(y)?.index()?,
                        _ => return None,
                    };
                    let pos = self.slot()?;
                    let operation = match op {
                        Native::Float(method) if args.len() == method.arity() => {
                            Op::Math(pos, method, a, b)
                        }
                        _ if args.len() == 2 => {
                            Op::DivideInt(pos, IntegerDivision::primitive(op)?, a, b)
                        }
                        _ => return None,
                    };
                    if self.count_calls {
                        self.ops.push(Op::Call(false));
                    }
                    self.ops.push(operation);
                    (dst, Name::Value(pos))
                }
                Instr::Not(dst, x) if self.up.is_some() => {
                    let i = self.read(x)?.index()?;
                    let pos = self.slot()?;
                    self.ops.push(Op::Not(pos, i));
                    (dst, Name::Value(pos))
                }
                Instr::Project(dst, x, index) if self.up.is_some() => {
                    let Name::Borrowed(parent) = self.read(x)? else {
                        return None;
                    };
                    (dst, self.input(inputs::Path::Field(parent, index))?)
                }
                Instr::Argument(dst, f, x, ready) if self.up.is_some() => {
                    let callee = self.read(f)?;
                    self.target(callee)?;
                    let actual = self.read(x)?;
                    if !ready {
                        pc = self.call(pc, dst, actual, Args::default(), false)?;
                        continue;
                    }
                    (dst, actual)
                }
                Instr::Cast(dst, x, id) => {
                    let input = self.read(x)?;
                    match &self.p.conversions[id as usize] {
                        Shape::List(item) if self.selecting() => {
                            let Shape::Number(base) = item.as_ref() else {
                                return None;
                            };
                            (dst, self.cast_selection(input, *base)?)
                        }
                        Shape::Number(base) if self.up.is_some() => {
                            let pos = self.slot()?;
                            self.ops.push(Op::Cast(pos, input.index()?, *base));
                            (dst, Name::Value(pos))
                        }
                        Shape::Number(Base::Float) => (dst, Name::Value(input.index()?)),
                        Shape::Callback(id) if self.up.is_some() => {
                            self.target(input)?;
                            (dst, self.environment(*id, &[input])?)
                        }
                        _ => return None,
                    }
                }
                Instr::Width(dst, id) => {
                    let rule = &self.p.widths[id as usize];
                    if rule.owner != Src::Local(0) {
                        // A curried callback may use its first stage
                        // as the owner. Require an available operand,
                        // even though the width itself must stay dead.
                        self.up?;
                        self.read(rule.owner)?;
                    }
                    for &x in rule.inputs.slice(self.p) {
                        self.read(x)?;
                    }
                    (dst, Name::Width)
                }
                // In mixed plans an unused width has no effect. Any
                // actual demand still needs the general word interpreter.
                Instr::Widen(dst, x, slot, _)
                    if self.up.is_none() && matches!(self.read(slot)?, Name::Width) =>
                {
                    (dst, Name::Value(self.read(x)?.index()?))
                }
                // The caller has already chosen this width. Recheck
                // its tag on every binding, including a cache hit.
                Instr::Widen(dst, x, slot, _) if self.up.is_some() => {
                    let Name::Borrowed(owner) = self.read(slot)? else {
                        return None;
                    };
                    let inputs::Kind::Width(tag) = self.inputs[owner as usize].kind else {
                        return None;
                    };
                    let value = self.read(x)?.index()?;
                    let result = match tag {
                        None | Some(Base::Int) => value,
                        Some(Base::Float) => {
                            let pos = self.slot()?;
                            self.ops.push(Op::Cast(pos, value, Base::Float));
                            pos
                        }
                        _ => return None,
                    };
                    (dst, Name::Value(result))
                }
                // All operands in this plan are already floats. As with
                // Widen, the dictionary is dead but the captures are live.
                Instr::SelectWidths(dst, f, slots) if self.up.is_none() => {
                    let env @ Name::Environment(..) = self.read(f)? else {
                        return None;
                    };
                    for &src in slots.slice(self.p) {
                        if !matches!(self.read(src)?, Name::Width | Name::Empty) {
                            return None;
                        }
                    }
                    (dst, env)
                }
                Instr::Closure(dst, id, inputs) if self.eligible(id) => {
                    if self.captures.len() + inputs.count as usize > LIMIT {
                        return None;
                    }
                    let first = u32::try_from(self.captures.len()).ok()?;
                    for &x in inputs.slice(self.p) {
                        let value = if self.traversal.is_some() && x == Src::Local(0) {
                            // Unused self may be saved by a curried stage.
                            // It cannot become an operand or a callee.
                            Name::Empty
                        } else {
                            self.read(x)?
                        };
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
                    let f = self.read(function)?;
                    pc = self.call(pc, dest, f, args, tail)?;
                    continue;
                }
                op @ (Instr::Return(_)
                | Instr::Build(..)
                | Instr::Leave(Src::Unit)
                | Instr::Store(..)
                | Instr::Send(..)
                | Instr::Primitive(_, Builtin::Abort, ..)) => match self.finish(pc, op)? {
                    Exit::Next(next) => {
                        pc = next;
                        continue;
                    }
                    Exit::Done(plan) => return Some(plan),
                },
                _ => return None,
            };
            self.locals.truncate(self.base + dst as usize);
            self.locals.push(name);
            pc += 1;
        }
        None
    }
}
