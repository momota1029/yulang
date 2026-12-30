//! One locally forced integer thunk under an abortive handler. Treat a
//! terminal request as an exit only if the installed arm is the nearest
//! visible one, accepts this payload, and cannot resume or forward it.
//! The handler never escapes and neither exit leaves pending operations.
use super::*;
use real::Op;
use smallvec::{SmallVec, smallvec};

type Slots = SmallVec<[Option<u8>; 8]>;
struct Lower<'a> {
    p: &'a Program,
    handler: &'a Handler,
    grant: usize,
    next: u8,
    ops: Vec<Op>,
    fuel: usize,
}

impl Lower<'_> {
    fn slot(&mut self) -> Option<u8> {
        let dest = self.next;
        if usize::from(dest) >= real::SLOTS {
            return None;
        }
        self.next += 1;
        Some(dest)
    }

    fn read(&mut self, locals: &Slots, s: Src) -> Option<u8> {
        match s {
            Src::Local(i) | Src::Take(i) => *locals.get(i as usize)?,
            Src::Small(k) => {
                let dst = self.slot()?;
                self.ops.push(Op::Integer(dst, k.into()));
                Some(dst)
            }
            _ => None,
        }
    }

    // Slots denote integers. The only comparison result is consumed by
    // the adjacent branch before it can reach a payload or a return.
    fn path(&mut self, mut pc: usize, mut locals: Slots, inside: bool) -> Option<u8> {
        loop {
            self.fuel = self.fuel.checked_sub(1)?;
            let instr = *self.p.code.get(pc)?;
            pc += 1;
            let (dst, value) = match instr {
                Instr::Return(s) => {
                    let x = self.read(&locals, s)?;
                    if !inside {
                        return Some(x);
                    }
                    return self.path(self.handler.normal, smallvec![None, None, Some(x)], false);
                }
                Instr::Send(_, key, payload) if inside => {
                    if !self.p.permissions[self.grant].allows(self.p.parents[key])
                        || !matches!(
                            self.p.ports[key].argument,
                            None | Some(Shape::Number(Base::Int))
                        )
                    {
                        return None;
                    }
                    let arm = self.handler.arms.iter().find(|a| a.operation == key)?;
                    if arm.keep {
                        return None;
                    }
                    let x = self.read(&locals, payload)?;
                    return self.path(arm.pc, smallvec![None, None, Some(x), None], false);
                }
                Instr::Binary(dst, op, x, y) => {
                    let a = self.read(&locals, x)?;
                    let b = self.read(&locals, y)?;
                    let out = self.slot()?;
                    self.ops.push(Op::Binary(out, op, a, b));
                    match op {
                        Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul => (dst, out),
                        Arithmetic::Less | Arithmetic::Greater | Arithmetic::Eq => {
                            let Instr::Unless(Src::Local(i) | Src::Take(i), no) =
                                *self.p.code.get(pc)?
                            else {
                                return None;
                            };
                            if i != dst || no <= pc || dst as usize > locals.len() {
                                return None;
                            }
                            locals.truncate(dst as usize);
                            locals.push(None);
                            let patch = self.ops.len();
                            self.ops.push(Op::Unless(out, 0));
                            let yes = self.path(pc + 1, locals.clone(), inside)?;
                            let join = self.slot()?;
                            self.ops.push(Op::Copy(join, yes));
                            let done = self.ops.len();
                            self.ops.push(Op::Jump(0));
                            self.ops[patch] = Op::Unless(out, u16::try_from(self.ops.len()).ok()?);
                            let alt = self.path(no, locals, inside)?;
                            self.ops.push(Op::Copy(join, alt));
                            self.ops[done] = Op::Jump(u16::try_from(self.ops.len()).ok()?);
                            return Some(join);
                        }
                        _ => return None,
                    }
                }
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    let op = real::IntegerDivision::primitive(op)?;
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    let a = self.read(&locals, x)?;
                    let b = self.read(&locals, y)?;
                    let out = self.slot()?;
                    self.ops.push(Op::DivideInt(out, op, a, b));
                    (dst, out)
                }
                _ => return None,
            };
            if dst == 0 || dst as usize > locals.len() {
                return None;
            }
            locals.truncate(dst as usize);
            locals.push(Some(value));
        }
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    // No active callback crossing can hide this new installation. The
    // sole delayed parameter may add one fresh guard of its own. Require
    // that guard to admit each request at the point it is decoded.
    pub(super) fn local_exits(&mut self, id: u32, sequence: Src, seed: i64) -> Option<(V, usize)> {
        let p = self.p;
        let f = &p.functions[id as usize];
        let begin = match p.code[f.pc] {
            Instr::Jump(to) if to > f.pc => to,
            Instr::Closure(..) => f.pc,
            _ => return None,
        };
        let [
            Instr::Closure(3, body, captured),
            Instr::Call {
                dest: 3,
                function: Src::Function(owner),
                args,
                tail: false,
                edge: Edge::Ordinary,
            },
            ..,
        ] = *p.code.get(begin..)?
        else {
            return None;
        };
        if !matches!(args.slice(p), [Src::Local(3) | Src::Take(3)])
            || !f.lists.is_empty()
            || captured.count > 4
            || self.crossings != 0
        {
            return None;
        }
        let handler = &p.functions[owner as usize];
        let Entry::Handle(table) = handler.entry else {
            return None;
        };
        if handler.arity != 1
            || handler.delayed != 1
            || handler.lexical != 0
            || handler.records != 0
            || !handler.lists.is_empty()
            || p.handlers[table].owner != Some(owner as usize)
        {
            return None;
        }
        let thunk = &p.functions[body as usize];
        if !strict(thunk)
            || thunk.arity != 0
            || !thunk.lists.is_empty()
            || thunk.lexical != captured.count as usize
        {
            return None;
        }
        let [
            Instr::Call {
                dest: 1,
                function: Src::Function(target),
                args: operands,
                tail,
                edge: Edge::Ordinary,
            },
            Instr::Return(Src::Local(1) | Src::Take(1)),
            ..,
        ] = *p.code.get(thunk.pc..)?
        else {
            return None;
        };
        let action = &p.functions[target as usize];
        if !strict(action)
            || action.lexical != 0
            || action.arity != operands.count as usize
            || !action.lists.is_empty()
            || action.arity > 4
        {
            return None;
        }
        // These are ordinary calls, including the force of the delayed
        // parameter. Check all their frame costs before the first item.
        let mut root = self.calls.last().map(|r| r.root);
        let mut left = self.depth.checked_sub(self.used)?;
        for (callee, tail) in [(id, false), (owner, false), (body, false), (target, tail)] {
            let (cost, next) = p.functions[callee as usize].enter(
                p,
                callee,
                root,
                CallMode {
                    edge: Edge::Ordinary,
                    tail,
                },
            );
            left = left.checked_sub(cost)?;
            root = Some(next);
        }
        let value = self.read(sequence).ok()?;
        let (xs, len) = Source::from(&value)?;
        if !(64..=lanes::MAX_CELLS).contains(&len)
            || !matches!(xs, Source::Range(_) | Source::Words(_))
        {
            return None;
        }
        let mut b = Lower {
            p,
            handler: &p.handlers[table],
            grant: handler.grants,
            next: 2,
            ops: Vec::new(),
            fuel: 64,
        };
        let mut outer = smallvec![None, Some(0), Some(1)];
        let mut env = SmallVec::<[u8; 4]>::new();
        for &s in captured.slice(p) {
            env.push(b.read(&outer, s)?);
        }
        let mut locals = smallvec![None];
        for &s in operands.slice(p) {
            let slot = match s {
                Src::Up(i) => *env.get(i as usize)?,
                Src::Small(_) => b.read(&outer, s)?,
                _ => return None,
            };
            locals.push(Some(slot));
        }
        outer.push(Some(b.path(action.pc, locals, true)?));
        let result = b.path(begin + 2, outer, false)?;
        let plan = real::Guarded {
            inputs: Box::new([]),
            code: real::Plan {
                ops: b.ops.into_boxed_slice(),
                outputs: Box::new([result]),
                tuple: false,
            },
        };
        let batch = self.lanes.get_or_insert_with(Default::default).traverse(
            &plan,
            &[Word::Unit; real::SLOTS],
            &xs,
            0,
            len,
            Some(Word::Int(seed)),
            None,
        )?;
        let V::Small(_) = batch.result else {
            return None;
        };
        let serial = self.serial.checked_add(len)?;
        let guards = if matches!(p.permissions[handler.grants], Permission::Glob) {
            0
        } else {
            len
        };
        self.activation = self.activation.checked_add(guards)?;
        self.serial = serial;
        Some((batch.result, len))
    }
}
