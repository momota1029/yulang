//! Classify the use of a captured continuation in an operation arm.
//! The only linear exit accepted here is a direct tail transfer through
//! a freshly installed delimiter. A value that escapes or branches
//! retains the ordinary multi-shot representation.
use super::*;
use smallvec::{SmallVec, smallvec};

pub(super) struct Transfer {
    pub grant: usize,
    pub operations: Vec<(Arithmetic, Input, Input)>,
    pub args: Vec<Input>,
    pub reply: Input,
}

#[derive(Clone, Copy)]
pub(super) enum Input {
    Owner(Src),
    Payload,
    Temporary(usize),
}

pub(super) fn select(p: &mut Program) {
    for id in 0..p.functions.len() {
        let f = &p.functions[id];
        if f.arity == 0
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
        if !f.single_force || f.delayed.count_ones() != 1 || f.charged {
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
    let arity = p.functions[owner].arity;
    let mut b = Builder {
        p,
        operations: Vec::new(),
        reply: None,
        fuel: 64,
    };
    let mut locals: Slots = (0..=arity)
        .map(|i| Symbol::Value(Input::Owner(Src::Local(i as u32))))
        .collect();
    locals[action + 1] = Symbol::Unavailable;
    locals.push(Symbol::Value(Input::Payload));
    locals.push(Symbol::Continuation);
    let (callee, inputs) = b.exit(pc, locals, None)?;
    let Input::Owner(target) = callee.value()? else {
        return None;
    };
    if target != Src::Function(owner as u32) && target != Src::Local(0) {
        return None;
    }
    if inputs.len() != arity || !matches!(inputs[action], Symbol::Reentry) {
        return None;
    }
    let args = inputs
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
    Some(Transfer {
        grant,
        operations: b.operations,
        args,
        reply: b.reply?,
    })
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
        if let Self::Value(v) = self {
            Some(v)
        } else {
            None
        }
    }
}

type Slots = SmallVec<[Symbol; 8]>;
struct Builder<'a> {
    p: &'a Program,
    operations: Vec<(Arithmetic, Input, Input)>,
    reply: Option<Input>,
    fuel: usize,
}

impl Builder<'_> {
    // Track data dependencies through copies, lexical captures and
    // pure arithmetic. Both the arm and its thunk have to end in a
    // transfer. The whitelist excludes any observable action before it.
    fn exit(
        &mut self,
        mut pc: usize,
        mut locals: Slots,
        captures: Option<&[Symbol]>,
    ) -> Option<(Symbol, Slots)> {
        loop {
            self.fuel = self.fuel.checked_sub(1)?;
            let op = *self.p.code.get(pc)?;
            pc += 1;
            let read = |x| match x {
                Src::Local(i) | Src::Shot(i) => locals.get(i as usize).copied(),
                Src::Up(i) | Src::CapturedShot(i) if captures.is_some() => {
                    captures?.get(i as usize).copied()
                }
                _ => Some(Symbol::Value(Input::Owner(x))),
            };
            let actuals = |xs: Args| {
                xs.slice(self.p)
                    .iter()
                    .copied()
                    .map(read)
                    .collect::<Option<Slots>>()
            };
            let (dst, out) = match op {
                Instr::Copy(dst, x) => (dst, read(x)?),
                Instr::Jump(to) if to >= pc => {
                    pc = to;
                    continue;
                }
                Instr::Binary(dst, op, x, y) => {
                    let i = self.operations.len();
                    self.operations
                        .push((op, read(x)?.value()?, read(y)?.value()?));
                    (dst, Symbol::Value(Input::Temporary(i)))
                }
                Instr::Closure(dst, id, up) if captures.is_none() && self.reply.is_none() => {
                    let f = &self.p.functions[id as usize];
                    if f.arity != 0 {
                        return None;
                    }
                    let up = actuals(up)?;
                    let (callee, args) =
                        self.exit(f.pc, smallvec![Symbol::Unavailable], Some(&up))?;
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
                    ..
                } => return Some((read(function)?, actuals(args)?)),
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
