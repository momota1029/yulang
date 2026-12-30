//! Symbolically follow strict register calls. Slots name immutable values
//! within a row, so Unpack and tag matching cost nothing in the loop.
//! Bound the entire exploration, including both sides of dynamic branches.
use super::*;

mod slots;

pub(super) fn compile<'a, const TRACE: bool>(
    vm: &Machine<'a, TRACE>,
    id: u32,
    up: &[V],
    initial: [i64; 2],
    pair: bool,
) -> Option<Plan<'a>> {
    lower(
        vm,
        id,
        up,
        initial,
        if pair { Goal::Pair } else { Goal::One },
    )
}

#[derive(Clone, Copy, PartialEq)]
enum Goal {
    One,
    Pair,
    Text,
}

pub(super) fn generating<'a, const TRACE: bool>(
    vm: &Machine<'a, TRACE>,
    id: u32,
    up: &[V],
) -> Option<Plan<'a>> {
    lower(vm, id, up, [0; 2], Goal::Text)
}

fn lower<'a, const TRACE: bool>(
    vm: &Machine<'a, TRACE>,
    id: u32,
    up: &[V],
    initial: [i64; 2],
    goal: Goal,
) -> Option<Plan<'a>> {
    let mut b = Builder {
        vm,
        plan: Plan {
            code: Vec::new(),
            words: initial.to_vec(),
            texts: vec![""],
            fields: Vec::new(),
            outputs: Vec::new(),
        },
        products: Vec::new(),
        fuel: 160,
    };
    let acc = if goal == Goal::Pair {
        b.tuple(vec![Term::Int(0), Term::Int(1)])
    } else {
        Term::Int(0)
    };
    let up = up.iter().map(|v| b.fixed(v)).collect::<Option<Vec<_>>>()?;
    let f = vm.p.functions.get(id as usize)?;
    let args = match f.arity {
        1 if goal == Goal::Text && f.next.is_none() => vec![Term::Int(0)],
        _ if goal == Goal::Text => return None,
        1 if f.next.is_some() => vec![acc],
        2 if f.next.is_none() => vec![acc, Term::Text(0)],
        _ => return None,
    };
    let frame = Frame::new(f, args, up)?;
    let mut path = Path {
        frame,
        callers: vec![],
        next: f.next,
        update: None,
    };
    let mut pending = Vec::new();
    loop {
        b.follow(&mut path, &mut pending, goal)?;
        let Some((branch, other)) = pending.pop() else {
            break;
        };
        let target = b.plan.code.len();
        let Action::Unless(_, to) = &mut b.plan.code[branch] else {
            return None;
        };
        *to = target;
        path = other;
    }
    Some(b.plan)
}

struct Builder<'m, 'a, const TRACE: bool> {
    vm: &'m Machine<'a, TRACE>,
    plan: Plan<'a>,
    products: Vec<Vec<Term>>,
    fuel: usize,
}

#[derive(Clone, Copy)]
enum Term {
    Int(usize),
    Text(usize),
    Decimal(usize),
    Concat(usize),
    Bit(bool),
    Test(usize),
    Tuple(usize),
    Tag(u32, Option<usize>),
    Reference(usize),
    List(usize),
    Fields(usize),
}

#[derive(Clone)]
struct Path {
    frame: Frame,
    callers: Vec<(u32, Frame)>,
    next: Option<u32>,
    update: Option<Update>,
}

#[derive(Clone)]
struct Frame {
    pc: usize,
    slots: Vec<Term>,
    up: Vec<Term>,
}

impl Frame {
    fn new(f: &Function, slots: Vec<Term>, up: Vec<Term>) -> Option<Self> {
        // compile::primitives::select admits only free, strict Code
        // entries. Follow any forwarding instructions in the body too.
        (f.strict.is_some() && f.records == 0 && f.lists.is_empty() && slots.len() == f.arity)
            .then_some(Self {
                pc: f.pc,
                slots,
                up,
            })
    }

    fn put(&mut self, dst: u32, values: &[Term]) -> Option<()> {
        let at = dst.checked_sub(1)? as usize;
        if at > self.slots.len() {
            return None;
        }
        self.slots.truncate(at);
        self.slots.extend_from_slice(values);
        Some(())
    }
}

impl<'a, const TRACE: bool> Builder<'_, 'a, TRACE> {
    fn follow(
        &mut self,
        path: &mut Path,
        pending: &mut Vec<(usize, Path)>,
        goal: Goal,
    ) -> Option<()> {
        use Instr::*;
        let p = self.vm.p;
        loop {
            self.fuel = self.fuel.checked_sub(1)?;
            let frame = &mut path.frame;
            let instr = *p.code.get(frame.pc)?;
            frame.pc += 1;
            let (dst, result) = match instr {
                Copy(d, x) => (d, self.read(frame, x)?),
                Jump(to) => {
                    frame.pc = to;
                    continue;
                }
                Unless(x, to) => {
                    match self.read(frame, x)? {
                        Term::Bit(false) => frame.pc = to,
                        Term::Bit(true) => (),
                        Term::Test(i) => {
                            let mut miss = path.clone();
                            miss.frame.pc = to;
                            pending.push((self.plan.code.len(), miss));
                            self.plan.code.push(Action::Unless(i, 0));
                        }
                        _ => return None,
                    }
                    continue;
                }
                Binary(d, op, x, y) => {
                    let x = self.read(frame, x)?;
                    let y = self.read(frame, y)?;
                    if goal == Goal::Text && op == Arithmetic::Add && !matches!(x, Term::Int(_)) {
                        let mut parts = self.parts(x)?;
                        parts.extend(self.parts(y)?);
                        // Sharing a subexpression can double its output
                        // on every use. Bound the expanded representation.
                        if parts.len() > 64 {
                            return None;
                        }
                        let i = self.plan.outputs.len();
                        self.plan.outputs.push(parts);
                        (d, Term::Concat(i))
                    } else {
                        (d, self.binary(x, op, y)?)
                    }
                }
                Format(d, x, None) if goal == Goal::Text => {
                    (d, Term::Decimal(self.read(frame, x)?.int()?))
                }
                Primitive(d, Builtin::Native(op), args, _) => {
                    let args = self.args(frame, args)?;
                    (d, self.native(op, &args)?)
                }
                Primitive(_, Builtin::Abort, _, _) => {
                    self.plan.code.push(Action::Retry);
                    return Some(());
                }
                Build(d, product) => {
                    let Product::Tuple(args) = p.products[product as usize] else {
                        return None;
                    };
                    let args = self.args(frame, args)?;
                    (d, self.tuple(args))
                }
                Unpack(d, x, n) => {
                    let Term::Tuple(i) = self.read(frame, x)? else {
                        return None;
                    };
                    let fields = &self.products[i];
                    if fields.len() != n as usize {
                        return None;
                    }
                    frame.put(d, fields)?;
                    continue;
                }
                Tag(d, id, value) => {
                    let payload = if let Some(src) = value {
                        let value = self.read(frame, src)?;
                        Some(self.product(vec![value]))
                    } else {
                        None
                    };
                    (d, Term::Tag(id, payload))
                }
                Case(x, arm, miss) => {
                    let Term::Tag(id, payload) = self.read(frame, x)? else {
                        return None;
                    };
                    let arm = &p.cases[arm as usize];
                    if p.tags[id as usize].name != arm.name {
                        frame.pc = miss;
                    } else if let Some(d) = arm.payload {
                        frame.put(d, &self.products[payload?])?;
                    }
                    continue;
                }
                Call {
                    dest,
                    function: Src::Function(id),
                    args,
                    edge: Edge::Ordinary,
                    ..
                } => {
                    let f = p.functions.get(id as usize)?;
                    if f.next.is_some() || path.callers.len() >= 8 {
                        return None;
                    }
                    let callee = Frame::new(f, self.args(frame, args)?, vec![])?;
                    path.callers.push((dest, std::mem::replace(frame, callee)));
                    continue;
                }
                Closure(d, id, args) if Some(id) == path.next && path.callers.is_empty() => {
                    // The intermediate closure must go directly to the
                    // second call. It cannot escape or cross a guard.
                    let Return(Src::Local(slot) | Src::Take(slot)) = *p.code.get(frame.pc)? else {
                        return None;
                    };
                    let f = p.functions.get(id as usize)?;
                    if slot != d || f.next.is_some() {
                        return None;
                    }
                    let up = self.args(frame, args)?;
                    *frame = Frame::new(f, vec![Term::Text(0)], up)?;
                    path.next = None;
                    continue;
                }
                Return(x) => {
                    let result = self.read(frame, x)?;
                    if let Some((dest, caller)) = path.callers.pop() {
                        *frame = caller;
                        (dest, result)
                    } else if path.next.is_some() {
                        return None;
                    } else {
                        if goal == Goal::Text {
                            let parts = self.parts(result)?;
                            let i = self.plan.outputs.len();
                            self.plan.outputs.push(parts);
                            self.plan.code.push(Action::Emit(i));
                            return Some(());
                        }
                        let output = if goal == Goal::Pair {
                            self.pair(result)?
                        } else {
                            [result.int()?, 1]
                        };
                        self.plan.code.push(Action::Finish(output, path.update));
                        return Some(());
                    }
                }
                Load(d, x) if goal != Goal::Text && path.update.is_none() => {
                    let Term::Reference(i) = self.read(frame, x)? else {
                        return None;
                    };
                    (d, Term::List(i))
                }
                Index(d, x, key) => {
                    let src = self.read(frame, x)?;
                    let key = self.read(frame, key)?.int()?;
                    match src {
                        Term::Fields(i) => {
                            let dst = self.text("");
                            self.plan.code.push(Action::Field(i, key, dst));
                            (d, Term::Text(dst))
                        }
                        Term::List(cell) => {
                            let n = self.word(0);
                            self.word(0);
                            self.plan.code.push(Action::Lookup(cell, key, n));
                            (d, self.tuple(vec![Term::Int(n), Term::Int(n + 1)]))
                        }
                        _ => return None,
                    }
                }
                Store(x, value, path_id) if goal != Goal::Text && path.update.is_none() => {
                    let Term::Reference(cell) = self.read(frame, x)? else {
                        return None;
                    };
                    let [PathItem::Index(key)] = p.updates[path_id as usize].as_slice() else {
                        return None;
                    };
                    let index = self.read(frame, *key)?.int()?;
                    let value = self.read(frame, value)?;
                    path.update = Some(Update {
                        cell,
                        index,
                        fields: self.pair(value)?,
                    });
                    continue;
                }
                _ => return None,
            };
            frame.put(dst, &[result])?;
        }
    }
}
