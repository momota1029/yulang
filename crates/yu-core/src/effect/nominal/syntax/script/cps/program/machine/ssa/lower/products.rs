//! Virtual aggregates carry already evaluated fields, never source
//! expressions. Repeated reads do not repeat a send or a state load.
use super::*;

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn tuple(&mut self, fields: Vec<Term>) -> Term {
        let index = self.products.len();
        self.products.push(fields);
        Term::Tuple(index)
    }

    pub(super) fn scalar_fields(&self, i: usize) -> bool {
        self.products[i].iter().all(|x| x.id().is_some())
    }

    pub(super) fn accumulator(&mut self, acc: u32) -> Option<Term> {
        let value = self.m.regs.get(self.m.base + acc as usize)?;
        if let V::Tuple(fields, false) = value {
            if !(2..=16).contains(&fields.len()) {
                return None;
            }
            let mut terms = Vec::with_capacity(fields.len());
            for field in fields.iter() {
                let slot = self.root(Word::number(field)?)?;
                terms.push(Term::Value(self.roots[slot]));
            }
            self.body.tuple_width = terms.len();
            return Some(self.tuple(terms));
        }
        let slot = self.initial(acc)?;
        Some(Term::Value(self.roots[slot]))
    }

    pub(super) fn carry(&self, k: &mut Continuation, result: Term) -> Option<()> {
        if self.body.tuple_width == 0 {
            return k.bind(self, 0, result.id()?);
        }
        let Term::Tuple(i) = result else { return None };
        if self.products[i].len() != self.body.tuple_width {
            return None;
        }
        for (slot, field) in self.products[i].iter().enumerate() {
            k.bind(self, slot, field.id()?)?;
        }
        Some(())
    }

    pub(super) fn collect(&mut self, result: Term) -> Option<()> {
        match result {
            Term::Value(id) => self.body.plan.mapped.push(id),
            Term::Tuple(i) if self.products[i].len() == 2 && self.scalar_fields(i) => {
                for field in &self.products[i] {
                    let id = field.id()?;
                    if self.kind(id) != Kind::Int {
                        return None;
                    }
                    self.body.plan.mapped.push(id);
                }
            }
            Term::List(_) | Term::Prefix(..) | Term::Tuple(_) | Term::Record(..) => {
                let root = self.row_layout(result, &mut 32)?;
                let width = self.body.plan.mapped.len();
                if !(1..=16).contains(&width) {
                    return None;
                }
                self.body.layout = Some(Arc::new(RowLayout { width, root }));
            }
            _ => return None,
        }
        Some(())
    }

    pub(super) fn product(&mut self, k: &Continuation, id: u32) -> Option<Term> {
        // Reading an external field can itself introduce tuple rows.
        let n = self.products.len();
        self.products.push(Vec::new());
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
            Product::Record(fields) if fields.len() <= 16 => {
                let mut names = Vec::new();
                for (key, x) in fields {
                    let name = key.as_ref()?;
                    if names.contains(name) {
                        return None;
                    }
                    names.push(name.clone());
                    values.push(self.read(k, *x)?);
                }
                self.names.push(names.into());
                Term::Record(n, self.names.len() - 1)
            }
            Product::Tuple(args) if args.count <= 16 => {
                for &x in args.slice(self.p) {
                    values.push(self.read(k, x)?);
                }
                Term::Tuple(n)
            }
            _ => return None,
        };
        self.products[n] = values;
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
                let (Term::List(items) | Term::Range(items)) = self.iterable(k, seq)? else {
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

// Expand only a bounded, already evaluated sequence. Each
// application gets the previous answer, even when the outer accumulator
// participates only after the last inner item.
impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn fold(
        &mut self,
        k: &mut Continuation,
        fun: Src,
        acc: u32,
        step: usize,
        limit: usize,
        d: usize,
    ) -> Option<usize> {
        let Instr::Step(item, seq, Src::Local(pos), exit) = *self.p.code.get(step)? else {
            return None;
        };
        if exit > limit
            || exit <= step
            || item != pos.checked_add(1)?
            || acc >= pos
            || pos.checked_sub(self.item)? as usize + 1 != k.slots.len()
        {
            return None;
        }
        let cursor = self.read(k, Src::Local(pos))?.id()?;
        if self.kind(cursor) != Kind::Int
            || !matches!(self.body.plan.nodes[cursor].op, Op::Constant(0))
        {
            return None;
        }
        let (i, len) = match self.iterable(k, seq)? {
            Term::List(i) | Term::Range(i) => (i, None),
            Term::Prefix(i, n) => (i, Some(n)),
            _ => return None,
        };
        let target = self.read(k, fun)?;
        let mut carry = self.read(k, Src::Local(acc))?;
        let n = self.products[i].len();
        for j in 0..n {
            let x = self.products[i][j];
            // The absent suffix must not evaluate a callback, send an
            // effect, or update the accumulator or the handler's state.
            if let Some(len) = len {
                let index = self.literal(Word::Int(j as i64))?;
                let test = self.binary(Arithmetic::Less, index, len)?;
                let skip = k.alternative();
                let split = self.split(test)?;
                let result = self.apply(k, target, vec![carry, x], CallMode::default(), d + 1)?;
                let alt = self.otherwise(split)?;
                self.join(alt)?;
                self.merge_state(k, &skip, test)?;
                carry = Term::Value(self.parameter(test, result.id()?, carry.id()?)?);
            } else {
                carry = self.apply(k, target, vec![carry, x], CallMode::default(), d + 1)?;
                carry.id()?;
            }
        }
        k.slots[acc.checked_sub(self.item)? as usize] = carry;
        // The traversal cursor is a private temporary. Do not assume
        // whether the VM would have advanced it or skipped the Step.
        *k.slots.last_mut()? = Term::Dead;
        Some(exit)
    }
}
