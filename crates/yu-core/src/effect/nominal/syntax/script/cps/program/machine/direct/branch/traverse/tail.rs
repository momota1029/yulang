//! Pass each input to a closed tail loop with fixed integer operands.
//! A private argument bank also absorbs partially completed back edges.
use super::*;

pub(super) struct Tail {
    target: u32,
    budget: usize,
    args: SmallVec<[Word; 4]>,
    positions: SmallVec<[usize; 2]>,
}

impl Tail {
    pub(super) fn read(
        p: &Program,
        constants: &[V],
        id: u32,
        root: u32,
        budget: usize,
    ) -> Option<Self> {
        let f = &p.functions[id as usize];
        if !strict(f) || f.lexical != 0 || f.arity != 1 {
            return None;
        }
        let Instr::Call {
            function: Src::Function(target),
            args: slots,
            tail: true,
            edge: Edge::Ordinary,
            ..
        } = p.code[f.pc]
        else {
            return None;
        };
        let child = &p.functions[target as usize];
        if !strict(child)
            || child.lexical != 0
            || !child.charged
            || child.arity != slots.count as usize
            || child.arity < 2
        {
            return None;
        }
        let mode = CallMode {
            tail: true,
            edge: Edge::Ordinary,
        };
        let (cost, next) = child.enter(p, target, Some(root), mode);
        if next != target {
            return None;
        }
        let budget = budget.checked_sub(cost)?;
        let mut args = SmallVec::new();
        let mut positions = SmallVec::new();
        for &src in slots.slice(p) {
            let x = match src {
                Src::Local(1) | Src::Take(1) => {
                    positions.push(args.len());
                    0
                }
                Src::Small(n) => i64::from(n),
                Src::Const(k) if let V::Small(x) = constants[k as usize] => x,
                _ => return None,
            };
            args.push(Word::Int(x));
        }
        if positions.is_empty() {
            return None;
        }
        Some(Self {
            target,
            budget,
            args,
            positions,
        })
    }

    pub(super) fn begin(
        &self,
        engine: &mut lanes::Engine,
        p: &Program,
        constants: &[V],
        len: usize,
    ) {
        engine
            .cycles
            .warm_many(p, constants, self.target, &self.args, len);
    }

    pub(super) fn at(&mut self, engine: &mut lanes::Engine, x: i64) -> Option<i64> {
        for &i in &self.positions {
            self.args[i] = Word::Int(x);
        }
        let Word::Int(n) = engine
            .cycles
            .run(self.budget, self.target, &mut self.args)?
        else {
            return None;
        };
        Some(n)
    }
}
