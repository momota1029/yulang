//! Choose a numeric operation after recursive calls have been connected
//! and external schemes instantiated. Precision is a separate dataflow:
//! adding a float to an int produces a float without making the result
//! cell forward the int tag to its own callers.
use super::super::{Arithmetic, Error, Op};
use super::{Base, System, Union};

pub(in super::super) struct Precision {
    left: usize,
    right: usize,
    result: usize,
    pc: usize,
    op: Op,
    floor: Rank,
}

impl Precision {
    pub(in super::super) fn new(
        op: Op,
        minimum: Base,
        left: usize,
        right: usize,
        result: usize,
        pc: usize,
    ) -> Result<Self, Error> {
        let floor = match (op.types().0, minimum) {
            (Base::Int, Base::Int) => Rank::Int,
            (Base::Int, Base::Rat) => Rank::Rat,
            (Base::Int, Base::Float) => Rank::Float,
            _ => return Err(Error::Inconsistent),
        };
        Ok(Self {
            left,
            right,
            result,
            pc,
            op,
            floor,
        })
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Rank {
    #[default]
    Int,
    Rat,
    Float,
    Text,
}

impl Rank {
    fn resolve(self, op: Op) -> Op {
        if self == Self::Text {
            return match op {
                Op::Add => Op::Append,
                Op::Eq => Op::TextEq,
                Op::Less => Op::TextLess,
                Op::Greater => Op::TextGreater,
                _ => op,
            };
        }
        let op = match op {
            Op::Add => Arithmetic::Add,
            Op::Sub => Arithmetic::Sub,
            Op::Mul => Arithmetic::Mul,
            Op::Div => Arithmetic::Div,
            Op::Eq => Arithmetic::Eq,
            Op::Less => Arithmetic::Less,
            Op::Greater => Arithmetic::Greater,
            _ => return op,
        };
        match self {
            Self::Rat => Op::Rational(op),
            Self::Float => Op::Real(op),
            Self::Int | Self::Text => unreachable!("already resolved"),
        }
    }
}

impl System {
    pub(super) fn resolve_precision<'a>(
        &mut self,
        cells: impl Iterator<Item = usize>,
        sites: impl Iterator<Item = (usize, &'a Precision)> + Clone,
        mut patch: impl FnMut(usize, usize, Op),
        ranks: &mut Vec<Rank>,
        work: &mut Vec<usize>,
    ) {
        ranks.resize(self.len(), Rank::Int);
        for i in cells {
            let ty = self.rows[i].lower;
            ranks[i] = match ty.widening() {
                _ if ty.contains(Base::Str) => Rank::Text,
                Some(Base::Float) => Rank::Float,
                Some(Base::Rat) => Rank::Rat,
                _ => continue,
            };
            work.push(i);
        }
        // Only the forward sweep uses these temporary edges. Equality
        // consumes widened arguments but returns a Boolean.
        for (_, s) in sites.clone() {
            if s.op.types().1 != Base::Bool {
                self.rows[s.left].successors.push(&mut self.lists, s.result);
                self.rows[s.right]
                    .successors
                    .push(&mut self.lists, s.result);
                // The floor belongs to this use, never to the inputs.
                // It reaches downstream users of arithmetic results, even
                // across a cycle. Comparisons always produce a Boolean.
                let seed = if s.op == Op::Div {
                    s.floor.max(Rank::Rat)
                } else {
                    s.floor
                };
                if ranks[s.result] < seed {
                    ranks[s.result] = seed;
                    work.push(s.result);
                }
            }
        }
        // Text selects concatenation at + and string comparison at ==, < and >.
        // The ordinary upper bounds still reject mixed operands.
        // Each cell increases at most three times, even in a recursive SCC.
        crate::inference::propagate(
            &mut (&*self, ranks.as_mut_slice()),
            work,
            |(graph, _), i| graph.rows[i].successors.slice(&graph.lists),
            |(_, ranks), i| &mut ranks[i],
            Rank::max,
        );
        for (i, s) in sites {
            if s.op.types().1 != Base::Bool {
                self.rows[s.left].successors.pop(&mut self.lists);
                self.rows[s.right].successors.pop(&mut self.lists);
            }
            let rank = ranks[s.left].max(ranks[s.right]).max(s.floor);
            if rank == Rank::Text && s.floor != Rank::Int {
                // A numeric dictionary cannot select string concatenation.
                let numeric = Union::atom(Base::Float).downward();
                self.require(s.left, numeric);
                self.require(s.right, numeric);
            }
            let op = if rank == Rank::Int {
                s.op
            } else {
                rank.resolve(s.op)
            };
            let (input, output) = op.types();
            self.require(s.left, Union::atom(input).downward());
            self.require(s.right, Union::atom(input).downward());
            self.seed(s.result, Union::atom(output));
            patch(i, s.pc, op);
        }
    }
}
