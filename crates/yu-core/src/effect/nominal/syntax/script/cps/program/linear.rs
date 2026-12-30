//! Classify the use of a captured continuation in an operation arm.
//! A direct tail transfer through a fresh delimiter may keep the
//! current stack. If an argument also retains the continuation as
//! data, that argument needs a snapshot of the original stack.
use super::*;
use smallvec::{SmallVec, smallvec};

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) struct Transfer {
    pub grant: usize,
    pub owner: u32,
    pub retained: bool,
    pub operations: Vec<Eval>,
    pub args: Vec<Input>,
    pub reply: Input,
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
#[cfg_attr(feature = "ssa", derive(Clone))]
pub(super) enum Eval {
    Binary(Arithmetic, Input, Input),
    List(Vec<Input>),
    Tuple(Vec<Input>),
    Integer(real::IntegerDivision, Input, Input),
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) enum Input {
    Saved,
    Owner(Src),
    Payload,
    Temporary(usize),
}

pub(super) fn select(p: &mut Program) {
    for id in 0..p.functions.len() {
        let f = &p.functions[id];
        if f.arity == 0
            && !matches!(f.depth, Depth::Reply)
            && let Some(x) = reply(p, f.pc)
        {
            p.functions[id].entry = Entry::Reply(x);
        }
    }
    for table in 0..p.handlers.len() {
        let Some(owner) = p.handlers[table].owner else {
            continue;
        };
        let f = &p.functions[owner];
        if !f.single_force || f.delayed.count_ones() != 1 || f.charged || f.erased != 0 {
            continue;
        }
        let action = f.delayed.trailing_zeros() as usize;
        let grant = f.grants + action;
        let Some(
            &[
                Instr::Enter(entry, width),
                Instr::Call {
                    dest,
                    function: Src::Local(param),
                    args,
                    ..
                },
                Instr::Leave(Src::Local(value)),
            ],
        ) = p.code.get(f.pc..f.pc + 3)
        else {
            continue;
        };
        if entry != table
            || width != f.arity as u32 + 1
            || param as usize != action + 1
            || args.count != 0
            || dest != width
            || value != width
        {
            continue;
        }
        // Single use of the delayed parameter is independent of the
        // number of times each arm uses a captured continuation.
        p.functions[owner].entry = Entry::Handle(table);
        for arm in 0..p.handlers[table].arms.len() {
            let a = &p.handlers[table].arms[arm];
            if !a.keep {
                continue;
            }
            if let Some(transfer) = compile(p, owner, action, a.pc, grant) {
                p.handlers[table].arms[arm].transfer = Some(p.transfers.len() as u32);
                p.transfers.push(transfer);
            }
        }
    }
}

// A nullary body can just tail-apply its sole capture to a constant.
// For an indirect callee, Argument would ask if that argument is
// delayed. The dynamic check for a raw resumption settles it as strict.
fn reply(p: &Program, pc: usize) -> Option<Src> {
    let (call, ready) = match p.code[pc] {
        Instr::Argument(dst, Src::Up(0), x, true) => (p.code[pc + 1], Some((dst, x))),
        op => (op, None),
    };
    let Instr::Call {
        function: Src::CapturedShot(0) | Src::Up(0),
        args,
        tail: true,
        edge: Edge::Ordinary,
        ..
    } = call
    else {
        return None;
    };
    let &[x] = args.slice(p) else { return None };
    let x = match ready {
        Some((dst, value)) if x == Src::Local(dst) => value,
        Some(_) => return None,
        None => x,
    };
    matches!(
        x,
        Src::Unit
            | Src::Small(_)
            | Src::Bit(_)
            | Src::Const(_)
            | Src::Function(_)
            | Src::Operation(_)
            | Src::Constructor(_)
    )
    .then_some(x)
}

fn compile(p: &Program, owner: usize, action: usize, pc: usize, grant: usize) -> Option<Transfer> {
    let (mut builder, locals) = Builder::arm(p, owner, action);
    let end = builder.exit::<false>(pc, locals, None)?;
    builder.finish(end, owner, action, grant)
}

#[cfg(feature = "ssa")]
mod choice;
#[cfg(feature = "ssa")]
pub(super) use choice::{branch, branch_grant};

#[cfg(feature = "ssa")]
pub(super) enum Response<'a> {
    Direct(&'a Transfer),
    Branch(Box<Choice>),
}

#[cfg(feature = "ssa")]
pub(super) struct Choice {
    pub prefix: Vec<Eval>,
    pub test: Input,
    pub yes: Path,
    pub no: Path,
}

#[cfg(feature = "ssa")]
pub(super) enum Path {
    Resume(Transfer),
    Stop {
        operations: Vec<Eval>,
        result: Input,
    },
    Branch(Box<Choice>),
}

#[derive(Clone, Copy)]
enum Symbol {
    Unavailable,
    Value(Input),
    Continuation,
    Reentry,
}

impl Symbol {
    fn value(self) -> Option<Input> {
        match self {
            Self::Value(v) => Some(v),
            Self::Continuation => Some(Input::Saved),
            _ => None,
        }
    }
}

type Slots = SmallVec<[Symbol; 8]>;
enum Exit {
    Call(Symbol, Slots),
    #[cfg(feature = "ssa")]
    Return(Input),
    #[cfg(feature = "ssa")]
    Split {
        test: Input,
        yes: usize,
        no: usize,
        locals: Slots,
    },
}

impl Exit {
    fn call(self) -> Option<(Symbol, Slots)> {
        match self {
            Self::Call(function, args) => Some((function, args)),
            #[cfg(feature = "ssa")]
            Self::Split { .. } | Self::Return(_) => None,
        }
    }
}

#[cfg_attr(feature = "ssa", derive(Clone))]
struct Builder<'a> {
    p: &'a Program,
    operations: Vec<Eval>,
    reply: Option<Input>,
    fuel: usize,
}

impl<'a> Builder<'a> {
    fn arm(p: &'a Program, owner: usize, action: usize) -> (Self, Slots) {
        let arity = p.functions[owner].arity;
        let mut locals: Slots = (0..=arity)
            .map(|i| Symbol::Value(Input::Owner(Src::Local(i as u32))))
            .collect();
        locals[action + 1] = Symbol::Unavailable;
        locals.push(Symbol::Value(Input::Payload));
        locals.push(Symbol::Continuation);
        (
            Self {
                p,
                operations: Vec::new(),
                reply: None,
                fuel: 64,
            },
            locals,
        )
    }

    fn finish(self, end: Exit, owner: usize, action: usize, grant: usize) -> Option<Transfer> {
        let arity = self.p.functions[owner].arity;
        let (callee, inputs) = end.call()?;
        let Input::Owner(target) = callee.value()? else {
            return None;
        };
        if target != Src::Function(owner as u32) && target != Src::Local(0) {
            return None;
        }
        if inputs.len() != arity || !matches!(inputs[action], Symbol::Reentry) {
            return None;
        }
        let args: Vec<_> = inputs
            .into_iter()
            .enumerate()
            .map(|(i, x)| {
                // This slot is forced on entry and has no remaining readers.
                if i == action {
                    Some(Input::Owner(Src::Unit))
                } else {
                    x.value()
                }
            })
            .collect::<Option<_>>()?;
        let reply = self.reply?;
        let retained = reply == Input::Saved
            || args.contains(&Input::Saved)
            || self.operations.iter().any(|op| match op {
                Eval::Binary(_, x, y) | Eval::Integer(_, x, y) => {
                    *x == Input::Saved || *y == Input::Saved
                }
                Eval::List(xs) | Eval::Tuple(xs) => xs.contains(&Input::Saved),
            });
        Some(Transfer {
            grant,
            owner: owner as u32,
            retained,
            operations: self.operations,
            args,
            reply,
        })
    }

    // Track data dependencies through copies, lexical captures and
    // pure arithmetic. A reply thunk must always end in a transfer.
    // Only an arm with no pending reentry may stop at a scalar return.
    fn exit<const CHOICE: bool>(
        &mut self,
        mut pc: usize,
        mut locals: Slots,
        captures: Option<&[Symbol]>,
    ) -> Option<Exit> {
        loop {
            self.fuel = self.fuel.checked_sub(1)?;
            let op = *self.p.code.get(pc)?;
            pc += 1;
            let read = |x| match x {
                Src::Local(i) | Src::Shot(i) => locals.get(i as usize).copied(),
                // The direct transfer pass precedes ownership marking.
                // A later scalar read may now consume its final operand.
                #[cfg(feature = "ssa")]
                Src::Take(i)
                    if CHOICE
                        && matches!(
                            op,
                            Instr::Binary(..)
                                | Instr::Copy(..)
                                | Instr::Return(..)
                                | Instr::Unless(..)
                        ) =>
                {
                    let Symbol::Value(value) = *locals.get(i as usize)? else {
                        return None;
                    };
                    Some(Symbol::Value(value))
                }
                #[cfg(feature = "ssa")]
                Src::Take(_) | Src::Global(_) if CHOICE => None,
                Src::Up(i) | Src::CapturedShot(i) if captures.is_some() => {
                    captures?.get(i as usize).copied()
                }
                _ => Some(Symbol::Value(Input::Owner(x))),
            };
            let operand = |src| {
                let value = read(src)?.value()?;
                // The SSA handler has one integer state parameter. Its
                // operations never carry the continuation as saved data.
                if CHOICE
                    && !matches!(
                        value,
                        Input::Owner(Src::Unit | Src::Small(_) | Src::Bit(_) | Src::Local(2))
                            | Input::Payload
                            | Input::Temporary(_)
                    )
                {
                    return None;
                }
                Some(value)
            };
            let actuals = |xs: Args| {
                xs.slice(self.p)
                    .iter()
                    .copied()
                    .map(read)
                    .collect::<Option<Slots>>()
            };
            let (dst, out) = match op {
                Instr::Copy(dst, x) if CHOICE => (dst, Symbol::Value(operand(x)?)),
                Instr::Copy(dst, x) => (dst, read(x)?),
                Instr::Jump(to) if to >= pc => {
                    pc = to;
                    continue;
                }
                #[cfg(feature = "ssa")]
                Instr::Return(x) if CHOICE && captures.is_none() && self.reply.is_none() => {
                    return Some(Exit::Return(operand(x)?));
                }
                #[cfg(feature = "ssa")]
                Instr::Unless(x, no)
                    if CHOICE && captures.is_none() && self.reply.is_none() && no >= pc =>
                {
                    return Some(Exit::Split {
                        test: operand(x)?,
                        yes: pc,
                        no,
                        locals,
                    });
                }
                Instr::Build(dst, id) if !CHOICE => {
                    let item = |src| read(src)?.value();
                    let op = match &self.p.products[id as usize] {
                        Product::Tuple(xs) => Eval::Tuple(
                            xs.slice(self.p)
                                .iter()
                                .copied()
                                .map(item)
                                .collect::<Option<_>>()?,
                        ),
                        Product::List(xs) => Eval::List(
                            xs.iter()
                                .map(|&(x, spread)| if spread { None } else { item(x) })
                                .collect::<Option<_>>()?,
                        ),
                        _ => return None,
                    };
                    let i = self.operations.len();
                    self.operations.push(op);
                    (dst, Symbol::Value(Input::Temporary(i)))
                }
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    let op = real::IntegerDivision::primitive(op)?;
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    let i = self.operations.len();
                    self.operations
                        .push(Eval::Integer(op, operand(x)?, operand(y)?));
                    (dst, Symbol::Value(Input::Temporary(i)))
                }
                Instr::Binary(dst, op, x, y) => {
                    let i = self.operations.len();
                    self.operations
                        .push(Eval::Binary(op, operand(x)?, operand(y)?));
                    (dst, Symbol::Value(Input::Temporary(i)))
                }
                Instr::Closure(dst, id, up) if captures.is_none() && self.reply.is_none() => {
                    let f = &self.p.functions[id as usize];
                    if f.arity != 0
                        || (CHOICE && !matches!(f.depth, Depth::Closed | Depth::Open(_)))
                    {
                        return None;
                    }
                    let up = actuals(up)?;
                    let (callee, args) = self
                        .exit::<CHOICE>(f.pc, smallvec![Symbol::Unavailable], Some(&up))?
                        .call()?;
                    if !matches!(callee, Symbol::Continuation) || args.len() != 1 {
                        return None;
                    }
                    self.reply = Some(args[0].value()?);
                    (dst, Symbol::Reentry)
                }
                Instr::Call {
                    function,
                    args,
                    tail: true,
                    edge: Edge::Ordinary,
                    ..
                } => return Some(Exit::Call(read(function)?, actuals(args)?)),
                _ => return None,
            };
            if dst as usize > locals.len() {
                return None;
            }
            locals.truncate(dst as usize);
            locals.push(out);
        }
    }
}
