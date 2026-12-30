//! Virtual aggregates carry already evaluated fields, never source
//! expressions. Repeated reads do not repeat a send or a state load.
use super::*;

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn product(&mut self, k: &Continuation, id: u32) -> Option<Term> {
        let n = self.products.len();
        let mut values = Vec::new();
        let t = match &self.p.products[id as usize] {
            Product::List(xs) if xs.len() <= 16 => {
                for &(x, spread) in xs {
                    if spread {
                        return None;
                    }
                    values.push(self.read(k, x)?);
                }
                Term::List(n)
            }
            Product::Tuple(args) if args.count <= 16 => {
                for &x in args.slice(self.p) {
                    values.push(self.read(k, x)?);
                }
                Term::Tuple(n)
            }
            _ => return None,
        };
        self.products.push(values);
        Some(t)
    }

    pub(super) fn unroll(
        &mut self,
        k: &mut Continuation,
        step: usize,
        limit: usize,
        d: usize,
    ) -> Option<usize> {
        let (pos, exit, rows, enter) = match self.p.code[step] {
            Instr::Step(dst, seq, Src::Local(pos), exit) if dst == pos + 1 => {
                let Term::List(items) = self.read(k, seq)? else {
                    return None;
                };
                let mut enter = step + 1;
                let mut rows = Vec::new();
                if let Instr::Unpack(out, Src::Local(r) | Src::Take(r), width) = self.p.code[enter]
                {
                    if out != dst + 1 || r != dst {
                        return None;
                    }
                    enter += 1;
                    for &x in &self.products[items] {
                        let Term::Tuple(fields) = x else {
                            return None;
                        };
                        if self.products[fields].len() != width as usize {
                            return None;
                        }
                        let mut args = vec![x];
                        args.extend_from_slice(&self.products[fields]);
                        rows.push(args);
                    }
                } else {
                    rows.extend(self.products[items].iter().map(|&x| vec![x]));
                }
                (pos, exit, rows, enter)
            }
            Instr::StepFields(pos, args, w, exit)
                if (1..=16).contains(&w) && args.count <= w * 16 && args.count % w == 0 =>
            {
                let mut rows = Vec::new();
                for row in args.slice(self.p).chunks_exact(w as usize) {
                    rows.push(
                        row.iter()
                            .map(|&x| self.read(k, x))
                            .collect::<Option<Vec<_>>>()?,
                    );
                }
                (pos, exit, rows, step + 1)
            }
            _ => return None,
        };
        let i = self.read(k, Src::Local(pos))?.id()?;
        if !matches!(self.body.plan.nodes[i].op, Op::Constant(0))
            || self.kind(i) != Kind::Int
            || exit > limit
            || exit <= enter
            || rows.is_empty()
        {
            return None;
        }
        let prefix = k
            .slots
            .get(..pos.checked_sub(self.item)? as usize)?
            .to_vec();
        let len = rows.len();
        for (i, args) in rows.into_iter().enumerate() {
            k.slots.clone_from(&prefix);
            k.slots
                .push(Term::Value(self.literal(Word::Int(i as i64))?));
            k.slots.extend(args);
            self.iteration(k, step, enter, exit, pos, d)?;
        }
        k.slots = prefix;
        k.slots
            .push(Term::Value(self.literal(Word::Int(len as i64))?));
        Some(exit)
    }
}
