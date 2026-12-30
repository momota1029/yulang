//! A short reduction over a fixed range can read one column per turn.
//! Lower the index calculation once, with a fresh position for the
//! induction variable. The gather validates a separate substitution at
//! every read. Accumulator operations keep the source order.
use super::*;
use inputs::{Input, Kind::Column};

pub(super) struct Reduction {
    start: usize,
    index: u8,
    width: u8,
    argument: u8,
    initial: u8,
}

impl Builder<'_> {
    pub(super) fn begin_reduction(&mut self, pc: usize, fun: Src, dst: u32) -> Option<usize> {
        if !self.stack.is_empty()
            || !self.branches.is_empty()
            || self.check.is_some()
            || self.traversal.as_ref()?.reduction.is_some()
        {
            return None;
        }
        let Instr::Step(_, seq, pos, exit) = *self.p.code.get(pc + 1)? else {
            return None;
        };
        let Name::Span(first, width @ 1..=16) = self.read(seq)? else {
            return None;
        };
        let pos = self.read(pos)?.index()?;
        if exit <= pc + 1
            || !self
                .ops
                .iter()
                .any(|op| matches!(op, Op::Integer(i, 0) if *i == pos))
        {
            return None;
        }
        let callee = self.read(fun)?;
        let Name::Environment(id, _) = callee else {
            return None;
        };
        let f = self.p.functions.get(id as usize)?;
        if f.arity != 2
            || f.strict != Some(id)
            || f.next.is_some()
            || f.records != 0
            || !f.lists.is_empty()
        {
            return None;
        }
        let initial = self.read(Src::Local(dst))?.index()?;
        let index = self.slot()?;
        self.ops.push(Op::Integer(index, i64::from(first)));
        // Deliberately unbound. It must occur only in the final
        // arithmetic operation, never in a captured subscript.
        let argument = self.slot()?;
        self.traversal.as_mut()?.reduction = Some(Reduction {
            start: self.ops.len(),
            index,
            width,
            argument,
            initial,
        });
        if self.count_calls {
            self.ops.push(Op::Call(false));
        }
        self.stack.push((self.base, exit));
        self.base = dst as usize;
        self.locals.truncate(self.base);
        self.locals
            .extend([callee, Name::Value(argument), Name::Value(index)]);
        Some(f.pc)
    }

    pub(super) fn reduction_read(&self) -> Option<(u8, u8)> {
        self.traversal
            .as_ref()?
            .reduction
            .as_ref()
            .map(|r| (r.index, 0))
    }

    pub(super) fn end_reduction(&mut self, out: &mut Output) -> Option<()> {
        let Some(r) = self.traversal.as_mut().and_then(|cx| cx.reduction.take()) else {
            return Some(());
        };
        if out.tuple || self.ops.len() <= r.start {
            return None;
        }
        let Op::Binary(dst, op @ (Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul), a, b) =
            self.ops.pop()?
        else {
            return None;
        };
        if out.positions.as_slice() != [dst] {
            return None;
        }
        let reverse = r.argument == b;
        let operand = if reverse {
            a
        } else if r.argument == a {
            b
        } else {
            return None;
        };
        let mut reads = self
            .inputs
            .iter()
            .enumerate()
            .filter_map(|(i, input)| match input.kind {
                Column(x, Some(read)) if read.turn == Some((r.index, 0)) => Some((i, x, read)),
                _ => None,
            });
        let (i, slot, mut read) = reads.next()?;
        if slot != operand || reads.next().is_some() {
            return None;
        }
        let path = self.inputs[i].path;
        // Reject even unused, potentially failing operations. Every
        // arithmetic operation of the body must feed the validated index.
        let mut needed = 1u64 << read.index;
        let mut calls = SmallVec::<[bool; 8]>::new();
        for &step in self.ops[r.start..].iter().rev() {
            match step {
                Op::Integer(x, _) => needed &= !(1 << x),
                Op::Call(tail) => calls.push(tail),
                Op::Binary(x, Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul, a, b)
                | Op::DivideInt(x, _, a, b)
                    if needed & (1 << x) != 0 =>
                {
                    needed = (needed & !(1 << x)) | (1 << a) | (1 << b);
                }
                _ => return None,
            }
        }
        if needed & (1 << r.argument) != 0 {
            return None;
        }
        let mut acc = r.initial;
        for turn in 0..r.width {
            let (x, next) = if turn == 0 {
                (slot, dst)
            } else {
                if self.inputs.len() >= inputs::LIMIT {
                    return None;
                }
                let x = self.slot()?;
                read.turn = Some((r.index, turn));
                self.inputs.push(Input {
                    path,
                    kind: Column(x, Some(read)),
                });
                self.borrowed.push(self.borrowed[i]);
                self.ops.extend(calls.iter().rev().copied().map(Op::Call));
                (x, self.slot()?)
            };
            let (a, b) = if reverse { (x, acc) } else { (acc, x) };
            self.ops.push(Op::Binary(next, op, a, b));
            acc = next;
        }
        out.positions[0] = acc;
        Some(())
    }
}
