//! Specialize a pure integer fold on an immutable tagged value. Follow
//! only decisions on known tags. Arithmetic still runs in source order
//! for each row. A large or shared tree can exhaust the expansion budget
//! without publishing a partial result.
use super::*;

#[derive(Clone, Copy)]
enum Bound<'a> {
    Value(&'a V),
    Fields(&'a [V]),
    Integer(i64),
    Slot(u8),
}

#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    Divide(real::IntegerDivision),
}

struct Step {
    op: Op,
    left: u8,
    right: u8,
    dst: u8,
}

struct Plan {
    values: [i64; 256],
    next: usize,
    steps: SmallVec<[Step; 16]>,
    fuel: usize,
}

impl Plan {
    fn reserve(&mut self) -> Option<u8> {
        let slot = u8::try_from(self.next).ok()?;
        self.next += 1;
        Some(slot)
    }

    fn slot(&mut self, x: Bound<'_>) -> Option<u8> {
        let n = match x {
            Bound::Slot(i) => return Some(i),
            Bound::Value(V::Small(n)) => *n,
            Bound::Integer(n) => n,
            _ => return None,
        };
        let dst = self.reserve()?;
        self.values[dst as usize] = n;
        Some(dst)
    }

    fn push<'a>(&mut self, op: Op, x: Bound<'a>, y: Bound<'a>) -> Option<Bound<'a>> {
        let dst = self.reserve()?;
        let left = self.slot(x)?;
        let right = self.slot(y)?;
        self.steps.push(Step {
            op,
            left,
            right,
            dst,
        });
        Some(Bound::Slot(dst))
    }

    fn fold(&mut self, answer: u8, xs: &Source, len: usize, seed: i64) -> Option<i64> {
        let values = &mut self.values;
        values[0] = seed;
        visit(xs, 0, len, |x| {
            values[1] = x;
            for step in &self.steps {
                let a = values[step.left as usize];
                let b = values[step.right as usize];
                values[step.dst as usize] = match step.op {
                    Op::Add => a.checked_add(b)?,
                    Op::Sub => a.checked_sub(b)?,
                    Op::Mul => a.checked_mul(b)?,
                    Op::Divide(op) => op.checked(a, b)?,
                };
            }
            values[0] = values[answer as usize];
            Some(())
        })?;
        Some(values[0])
    }
}

struct Frame {
    pc: usize,
    root: u32,
    budget: usize,
    base: usize,
    dest: u32,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn fixed_tree(
        &self,
        id: u32,
        up: &[V],
        sequence: Src,
        seed: i64,
    ) -> Option<(V, usize)> {
        let f = &self.p.functions[id as usize];
        let Instr::Call {
            function: Src::Function(target),
            args,
            ..
        } = self.p.code[f.pc]
        else {
            return None;
        };
        let child = &self.p.functions[target as usize];
        if child.arity != 2
            || !strict(child)
            || child.lexical != 0
            || !child.lists.is_empty()
            || !matches!(self.p.code[child.pc], Instr::Case(..))
            || !args
                .slice(self.p)
                .iter()
                .any(|s| matches!(s, Src::Global(_) | Src::Up(_)))
        {
            return None;
        }
        let seq = self.read(sequence).ok()?;
        let (xs, len) = Source::from(&seq)?;
        if !(64..=lanes::MAX_CELLS).contains(&len) {
            return None;
        }
        let parent = self.calls.last().map(|f| f.root);
        let (cost, root) = f.enter(self.p, id, parent, CallMode::default());
        let mut frame = Frame {
            pc: f.pc,
            root,
            budget: self.depth.checked_sub(self.used)?.checked_sub(cost)?,
            base: 0,
            dest: 0,
        };
        let mut stack = SmallVec::<[Frame; 8]>::new();
        // Register zero is the callee, never an arithmetic operand.
        let mut regs = SmallVec::<[Bound<'_>; 32]>::new();
        regs.extend([Bound::Slot(0), Bound::Slot(1)]);
        let mut plan = Plan {
            values: [0; 256],
            next: 2,
            steps: SmallVec::new(),
            fuel: 1024,
        };
        loop {
            plan.fuel = plan.fuel.checked_sub(1)?;
            let instr = *self.p.code.get(frame.pc)?;
            frame.pc += 1;
            let read = |x| match x {
                Src::Local(i) | Src::Take(i) => {
                    regs.get(frame.base + i.checked_sub(1)? as usize).copied()
                }
                Src::Up(i) if stack.is_empty() => Some(Bound::Value(up.get(i as usize)?)),
                Src::Global(i) => Some(Bound::Value(self.globals.get(i as usize)?.as_ref()?)),
                Src::Const(i) => Some(Bound::Value(self.constants.get(i as usize)?)),
                Src::Small(k) => Some(Bound::Integer(i64::from(k))),
                _ => None,
            };
            let (dst, out) = match instr {
                Instr::Case(src, i, miss) => {
                    let Bound::Value(subject) = read(src)? else {
                        return None;
                    };
                    if subject.mobile() {
                        return None;
                    }
                    let tag = subject.variant_tag()?;
                    let arm = &self.p.cases[i as usize];
                    if tag.name != arm.name {
                        frame.pc = miss;
                        continue;
                    }
                    let Some(dst) = arm.payload else {
                        continue;
                    };
                    let payload = match subject {
                        V::Variant(v, false) => Bound::Value(v.1.as_ref()?),
                        _ => Bound::Fields(subject.node_parts()?.1),
                    };
                    (dst, payload)
                }
                Instr::Unpack(dst, x, n) => {
                    let fields = match read(x)? {
                        Bound::Value(V::Tuple(fields, false)) => fields.as_slice(),
                        Bound::Fields(fields) => fields,
                        _ => return None,
                    };
                    if fields.len() != n as usize || n > 8 {
                        return None;
                    }
                    let end = frame.base + dst.checked_sub(1)? as usize;
                    if end > regs.len() {
                        return None;
                    }
                    regs.truncate(end);
                    regs.extend(fields.iter().map(Bound::Value));
                    continue;
                }
                Instr::Call {
                    dest,
                    function: Src::Function(callee),
                    tail: false,
                    edge: edge @ (Edge::Ordinary | Edge::Invoke),
                    args,
                } if callee == target && stack.len() < 48 => {
                    let &[a, b] = args.slice(self.p) else {
                        return None;
                    };
                    let inputs = [read(a)?, read(b)?];
                    let (cost, root) = child.enter(
                        self.p,
                        target,
                        Some(frame.root),
                        CallMode { tail: false, edge },
                    );
                    let budget = frame.budget.checked_sub(cost)?;
                    frame.dest = dest;
                    stack.push(frame);
                    frame = Frame {
                        pc: child.pc,
                        root,
                        budget,
                        base: regs.len(),
                        dest: 0,
                    };
                    regs.extend(inputs);
                    continue;
                }
                Instr::Copy(dst, x) => (dst, read(x)?),
                Instr::Binary(dst, op, x, y) => {
                    let op = match op {
                        Arithmetic::Add => Op::Add,
                        Arithmetic::Sub => Op::Sub,
                        Arithmetic::Mul => Op::Mul,
                        _ => return None,
                    };
                    (dst, plan.push(op, read(x)?, read(y)?)?)
                }
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    let op = Op::Divide(real::IntegerDivision::primitive(op)?);
                    (dst, plan.push(op, read(x)?, read(y)?)?)
                }
                Instr::Return(x) => {
                    let result = read(x)?;
                    let Some(caller) = stack.pop() else {
                        let answer = plan.slot(result)?;
                        return Some((V::Small(plan.fold(answer, &xs, len, seed)?), len));
                    };
                    regs.truncate(frame.base);
                    frame = caller;
                    (frame.dest, result)
                }
                _ => return None,
            };
            let end = frame.base + dst.checked_sub(1)? as usize;
            if end > regs.len() {
                return None;
            }
            regs.truncate(end);
            regs.push(out);
        }
    }
}
