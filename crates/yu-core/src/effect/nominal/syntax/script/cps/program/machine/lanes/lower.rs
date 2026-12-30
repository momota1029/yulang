//! Assign one representation to each operand of a guarded plan. The
//! captures are parameters, not literals, even in the native code.
use super::*;
use real::{Guarded, Op, inputs};
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod actuals;

impl Kernel {
    pub(super) fn lower(
        plan: &Guarded,
        captures: &[Word; real::SLOTS],
        seed: Option<Kind>,
        item: Kind,
        row: Option<u32>,
    ) -> Option<Self> {
        Self::lower_fields(plan, captures, seed.as_slice(), item, row)
    }

    pub(super) fn lower_fields(
        plan: &Guarded,
        captures: &[Word; real::SLOTS],
        seeds: &[Kind],
        item: Kind,
        row: Option<u32>,
    ) -> Option<Self> {
        Self::lower_checked(plan, captures, seeds, item, row, 0)
    }

    pub(super) fn lower_checked(
        plan: &Guarded,
        captures: &[Word; real::SLOTS],
        seeds: &[Kind],
        item: Kind,
        row: Option<u32>,
        skip: u64,
    ) -> Option<Self> {
        let selecting = seeds.is_empty() && plan.code.tuple;
        let outputs = if selecting { 2 } else { seeds.len().max(1) };
        if seeds.len() > MAX_FIELDS || plan.code.outputs.len() != outputs {
            return None;
        }
        let mut b = Builder {
            skip,
            names: [None; real::SLOTS],
            nodes: Vec::with_capacity(plan.code.ops.len() + plan.inputs.len() + 2),
            counts: (0, 0),
        };
        for (i, &kind) in seeds.iter().enumerate() {
            b.names[i] = Some(b.push(kind, Expr::Seed(i as Slot))?);
        }
        b.names[seeds.len()] = Some(b.push(item, Expr::Item)?);
        let mut column = 0;
        for input in &plan.inputs {
            if let inputs::Kind::Column(pos, _) = input.kind {
                if item != Kind::Int {
                    return None;
                }
                let kind = Kind::of(captures[pos as usize])?;
                b.names[pos as usize] = Some(b.push(kind, Expr::Column(column))?);
                column += 1;
                continue;
            }
            let inputs::Kind::Value(pos) = input.kind else {
                continue;
            };
            let kind = Kind::of(captures[pos as usize])?;
            let op = if matches!(input.path, inputs::Path::Up(i) if Some(i) == row) {
                if kind != Kind::Int {
                    return None;
                }
                Expr::Row
            } else {
                Expr::Capture(pos)
            };
            b.names[pos as usize] = Some(b.push(kind, op)?);
        }
        let selection = selecting.then(|| [plan.code.outputs[0], plan.code.outputs[1]]);
        b.sequence(&plan.code.ops, 0, plan.code.ops.len(), selection)?;
        let mut outputs = SmallVec::new();
        for (i, &result) in plan.code.outputs.iter().enumerate() {
            let output = b.get(result)?;
            let kind = b.kind(output);
            if seeds.get(i).is_some_and(|&k| k != kind)
                || (selecting && i == 1 && kind != Kind::Bit)
            {
                return None;
            }
            outputs.push(output);
        }
        // A carried field is itself an output. Starting from all of
        // them covers both the last store and the next iteration's
        // seeds. Each operand has a smaller index than its user.
        for &out in &outputs {
            let node = &mut b.nodes[out as usize];
            node.exposed = node.kind == Kind::Real;
        }
        for i in (0..b.nodes.len()).rev() {
            if b.nodes[i].exposed
                && let Expr::Choose(_, x, y) = b.nodes[i].op
            {
                b.nodes[x as usize].exposed = true;
                b.nodes[y as usize].exposed = true;
            }
        }
        Some(Self {
            nodes: b.nodes,
            outputs,
            fold: !seeds.is_empty(),
            counts: b.counts,
        })
    }
}

struct Builder {
    skip: u64,
    names: [Option<Slot>; real::SLOTS],
    nodes: Vec<Node>,
    counts: (usize, usize),
}

impl Builder {
    fn get(&self, index: u8) -> Option<Slot> {
        self.names[index as usize]
    }

    fn kind(&self, id: Slot) -> Kind {
        self.nodes[id as usize].kind
    }

    fn push(&mut self, kind: Kind, op: Expr) -> Option<Slot> {
        let op = self.constant(op).map_or(op, Expr::Fixed);
        // Forward joins often duplicate the operands of both arms.
        // All inputs are immutable within a step. Keep the lookup
        // bounded even for plans close to the numbering limit.
        if let Some((i, _)) = self
            .nodes
            .iter()
            .enumerate()
            .rev()
            .take(16)
            .find(|(_, n)| n.kind == kind && n.op == op)
        {
            return Some(i as Slot);
        }
        let dst = Slot::try_from(self.nodes.len()).ok()?;
        let mut uses = Uses {
            row: op == Expr::Row,
            item: matches!(op, Expr::Item | Expr::Column(_)),
            seed: matches!(op, Expr::Seed(_)),
        };
        op.visit(|i| {
            let source = self.nodes[i as usize].uses;
            uses.row |= source.row;
            uses.item |= source.item;
            uses.seed |= source.seed;
        });
        self.nodes.push(Node {
            op,
            kind,
            uses,
            exposed: false,
        });
        Some(dst)
    }

    // A literal subexpression can be part of the step itself, e.g.
    // the integer coefficient of a real multiplication. Keep the
    // original instruction on a failed check, even on a dead arm.
    // Captures are arguments to the native code, never constants.
    fn constant(&self, op: Expr) -> Option<i64> {
        let read = |i: Slot| match self.nodes[i as usize].op {
            Expr::Fixed(v) => Some(v),
            _ => None,
        };
        match op {
            Expr::Float(i) => {
                let n = read(i)?;
                (n.unsigned_abs() <= 1 << 53).then(|| (n as f64).to_bits() as i64)
            }
            Expr::Binary(op, x, y) => portable::apply(self.kind(x), op, read(x)?, read(y)?),
            Expr::DivideInt(op, x, y) => op.checked(read(x)?, read(y)?),
            Expr::Not(i) => Some(1 - read(i)?),
            _ => None,
        }
    }

    fn real(&mut self, x: Slot) -> Option<Slot> {
        match self.kind(x) {
            Kind::Real => Some(x),
            Kind::Int => self.push(Kind::Real, Expr::Float(x)),
            Kind::Bit => None,
        }
    }

    fn binary(&mut self, op: Arithmetic, x: Slot, y: Slot) -> Option<Slot> {
        use Arithmetic::*;
        let (x, y) = match (self.kind(x), self.kind(y)) {
            (Kind::Int, Kind::Int) if op != Div => (x, y),
            (Kind::Bit, Kind::Bit) if op == Eq => (x, y),
            (Kind::Real, _) | (_, Kind::Real) => (self.real(x)?, self.real(y)?),
            _ => return None,
        };
        let kind = if matches!(op, Less | Eq | Greater) {
            Kind::Bit
        } else {
            self.kind(x)
        };
        self.push(kind, Expr::Binary(op, x, y))
    }

    fn sequence(
        &mut self,
        ops: &[Op],
        mut pc: usize,
        end: usize,
        selection: Option<[u8; 2]>,
    ) -> Option<()> {
        while pc < end {
            let (dst, id) = match ops[pc] {
                Op::Literal(d, bits) => (d, self.push(Kind::Real, Expr::Fixed(bits as i64))?),
                Op::Bit(d, b) => (d, self.push(Kind::Bit, Expr::Fixed(i64::from(b)))?),
                Op::Integer(d, n) => (d, self.push(Kind::Int, Expr::Fixed(n))?),
                Op::Binary(d, ..) | Op::DivideInt(d, ..) if self.skip & (1 << d) != 0 => {
                    pc += 1;
                    continue;
                }
                Op::Binary(d, op, x, y) => (d, self.binary(op, self.get(x)?, self.get(y)?)?),
                Op::Math(d, method, x, y) => {
                    let a = self.real(self.get(x)?)?;
                    let b = if x == y { a } else { self.real(self.get(y)?)? };
                    (d, self.push(Kind::Real, Expr::Math(method, a, b))?)
                }
                Op::DivideInt(d, op, x, y) => {
                    let (x, y) = (self.get(x)?, self.get(y)?);
                    if self.kind(x) != Kind::Int || self.kind(y) != Kind::Int {
                        return None;
                    }
                    (d, self.push(Kind::Int, Expr::DivideInt(op, x, y))?)
                }
                Op::Not(d, x) => {
                    let x = self.get(x)?;
                    if self.kind(x) != Kind::Bit {
                        return None;
                    }
                    (d, self.push(Kind::Bit, Expr::Not(x))?)
                }
                Op::Cast(d, x, to) => {
                    let x = self.get(x)?;
                    let y = match (self.kind(x), to) {
                        (_, Base::Float) => self.real(x)?,
                        (Kind::Int, Base::Int) | (Kind::Bit, Base::Bool) => x,
                        _ => return None,
                    };
                    (d, y)
                }
                Op::Unless(test, other) => {
                    pc =
                        self.branch(ops, self.get(test)?, pc + 1, other as usize, end, selection)?;
                    continue;
                }
                Op::Call(tail) => {
                    self.counts.0 += 1;
                    self.counts.1 += usize::from(tail);
                    pc += 1;
                    continue;
                }
                // Only the structured joins emitted by real::lower
                // can copy a value or leave the current control flow.
                Op::Stop | Op::Copy(..) | Op::Jump(_) => return None,
            };
            self.names[dst as usize] = Some(id);
            pc += 1;
        }
        Some(())
    }

    // Each arm copies its results to the same fresh join slots. Number
    // both pure arms before selecting. A failed speculative operation
    // discards the tentative block even when its arm was not taken.
    fn branch(
        &mut self,
        ops: &[Op],
        test: Slot,
        first: usize,
        other: usize,
        end: usize,
        selection: Option<[u8; 2]>,
    ) -> Option<usize> {
        if self.kind(test) != Kind::Bit || other < first + 2 || other >= end {
            return None;
        }
        let Op::Jump(after) = ops[other - 1] else {
            return None;
        };
        let after = after as usize;
        if after <= other || after > end {
            return None;
        }
        let (mut yes, mut no) = (other - 1, after);
        let mut joins = SmallVec::<[(_, _, _); 2]>::new();
        while yes > first && no > other {
            let (Op::Copy(dst, a), Op::Copy(join, b)) = (ops[yes - 1], ops[no - 1]) else {
                break;
            };
            if dst != join {
                break;
            }
            joins.push((dst, a, b));
            yes -= 1;
            no -= 1;
        }
        if joins.is_empty() {
            return None;
        }
        // Only trace the final (payload, mask) through copies at the
        // end of an arm. An intermediate pair could have other users.
        // Copies were collected in reverse order.
        let (left, right) = match joins.as_slice() {
            &[(mask, p, q), (value, a, b)] if after == end && selection == Some([value, mask]) => {
                (Some([a, p]), Some([b, q]))
            }
            _ => (None, None),
        };
        match (&ops[first..yes], &ops[other..no]) {
            ([Op::Stop], _) => {
                self.push(Kind::Bit, Expr::Check(test, false))?;
                self.sequence(ops, other, no, right)?;
                for (dst, _, b) in joins {
                    self.names[dst as usize] = Some(self.get(b)?);
                }
            }
            (_, [Op::Stop]) => {
                self.push(Kind::Bit, Expr::Check(test, true))?;
                self.sequence(ops, first, yes, left)?;
                for (dst, a, _) in joins {
                    self.names[dst as usize] = Some(self.get(a)?);
                }
            }
            _ => {
                let before = self.counts;
                self.sequence(ops, first, yes, left)?;
                let counts = std::mem::replace(&mut self.counts, before);
                self.sequence(ops, other, no, right)?;
                // Call markers are emitted only in observation mode.
                if counts != self.counts {
                    return None;
                }
                // MaskedJoin.absent_left / absent_right. A skipped
                // row carries the item as a placeholder, whose kind
                // may differ from the selected column. Both arms and
                // their guards have already been lowered above.
                if let (Some([a, p]), Some([b, q])) = (left, right) {
                    let absent = |mask| {
                        self.get(mask).is_some_and(|i| {
                            let n = &self.nodes[i as usize];
                            n.kind == Kind::Bit && n.op == Expr::Fixed(0)
                        })
                    };
                    if absent(p) {
                        joins[1].1 = b;
                    } else if absent(q) {
                        joins[1].2 = a;
                    }
                }
                for (dst, left, right) in joins {
                    let (a, b) = (self.get(left)?, self.get(right)?);
                    if self.kind(a) != self.kind(b) {
                        return None;
                    }
                    let out = if a == b {
                        a
                    } else {
                        self.push(self.kind(a), Expr::Choose(test, a, b))?
                    };
                    self.names[dst as usize] = Some(out);
                }
            }
        }
        Some(after)
    }
}
