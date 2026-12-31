//! Run the strict producer completely before any consumer starts. A
//! non-integer result or failed check leaves the original Map untouched.
use super::*;

mod affine;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super::super) fn map_pairs(&mut self, id: u32, up: &[V], seq: Src) -> Option<V> {
        let p = self.p;
        let f = p.functions.get(id as usize)?;
        if !matches!(f.entry, Entry::Code)
            || f.arity != 1
            || f.lexical != up.len()
            || f.delayed != 0
            || f.erased != 0
            || f.records != 0
            || !f.lists.is_empty()
        {
            return None;
        }
        let source = self.read(seq).ok()?;
        let (xs, len) = batch::Source::from(&source)?;
        if !(8..=lanes::MAX_CELLS / 2).contains(&len) {
            return None;
        }
        let mut state = State::new(p, f.pc, up);
        state.first_temp = 2;
        state.regs[1] = Some(Input::Item);
        state.regs[2] = None;
        let (code, Instr::Build(dst, product)) = state.prefix(None)? else {
            return None;
        };
        let Product::Tuple(args) = p.products.get(product as usize)? else {
            return None;
        };
        let &[a, b] = args.slice(p) else { return None };
        if !matches!(p.code.get(state.pc), Some(Instr::Return(Src::Local(i) | Src::Take(i))) if *i == dst)
        {
            return None;
        }
        let (cost, _) = f.enter(
            p,
            id,
            self.calls.last().map(|r| r.root),
            CallMode::default(),
        );
        if self.used.checked_add(cost)? > self.depth {
            return None;
        }
        let (a, b) = (state.read(a)?, state.read(b)?);
        let direct::Word::Int(_) = xs.word(0)? else {
            return None;
        };
        let direct = || {
            if let batch::Source::Range(first) = xs
                && let Some(fields) = affine::series(first, len, &code, [a, b])
            {
                return Some(V::pair_series(fields, len));
            }
            let mut slots = Bank::default();
            let mut rows = Vec::new();
            rows.try_reserve_exact(len).ok()?;
            for i in 0..len {
                let direct::Word::Int(x) = xs.word(i)? else {
                    return None;
                };
                let item = V::Small(x);
                evaluate(&code, 0, &mut slots, &item, None)?;
                rows.push([
                    a.integer(&slots, &item, None)?,
                    b.integer(&slots, &item, None)?,
                ]);
            }
            Some(V::pairs(rows))
        };
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if len >= 64
            && let batch::Source::Range(first) = xs
        {
            return self.promote_range::<true>(first, len, direct);
        }
        direct()
    }
}
