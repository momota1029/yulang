//! §3b.6. All branches share one lexical environment at the guard.
//! The first match commits its bindings in one parallel move.
use super::*;

impl Compiler<'_> {
    pub(super) fn choices(&mut self, p: &Node, x: Src, fail: &mut Miss, d: usize) -> Check<()> {
        let mut choices = alternatives(p)?.into_iter().peekable();
        let start = self.top;
        let old = self.bound.len();
        let mut names = None;
        let mut done = Vec::new();
        let mut total = false;
        while let Some((head, aliases)) = choices.next() {
            let mut miss = Miss::default();
            self.top = start;
            self.pattern(&head, x, &mut miss, d + 1)?;
            for name in aliases {
                self.bind(&name, x)
            }
            let mut bound = self.bound[old..].to_vec();
            bound.sort_unstable();
            let expected = names.get_or_insert_with(|| bound.clone());
            if expected != &bound {
                return Err(unsupported(p));
            }
            if !bound.is_empty() {
                let values = bound
                    .iter()
                    .map(|name| self.read(name, p))
                    .collect::<Check<Vec<_>>>()?;
                let args = self.args(&values);
                self.emit(Instr::Gather(start, args));
            }
            self.close(old);
            if choices.peek().is_none() {
                // The source checker validates total bindings. If an
                // earlier branch has no miss edge, later failures are
                // unreachable. Retain their checks and an explicit
                // missing instruction rather than reading unbound slots.
                if fail.irrefutable && total && !miss.sites.is_empty() {
                    done.push(self.emit(Instr::Jump(0)));
                    for site in miss.sites {
                        self.patch(site);
                    }
                    self.emit(Instr::Missing);
                } else {
                    fail.sites.extend(miss.sites);
                }
            } else {
                total |= miss.sites.is_empty();
                done.push(self.emit(Instr::Jump(0)));
                for site in miss.sites {
                    self.patch(site)
                }
            }
        }
        for site in done {
            self.patch(site)
        }
        self.top = start;
        for name in names.ok_or_else(|| unsupported(p))? {
            self.bind(&name, Src::Local(self.top));
            self.top += 1;
        }
        Ok(())
    }

    pub(super) fn interval(&mut self, p: &Node, x: Src, fail: &mut Miss) -> Check<()> {
        let Atom::Int { lo, hi } = Atom::read(&self.lib.exports, p)? else {
            return Err(unsupported(p));
        };
        if lo == hi {
            let n = self.constant(Value::Num(lo.ok_or_else(|| unsupported(p))?));
            self.test(x, Arithmetic::Eq, n, fail);
            return Ok(());
        }
        for (bound, op) in [(lo, Arithmetic::Less), (hi, Arithmetic::Greater)] {
            if let Some(bound) = bound {
                let n = self.constant(Value::Num(bound));
                let slot = self.top;
                let outside = self.produce(slot, Instr::Binary(slot, op, x, n));
                let hit = self.produce(slot, Instr::Not(slot, outside));
                fail.sites.push(self.emit(Instr::Unless(hit, 0)));
                self.top = slot;
            }
        }
        Ok(())
    }

    pub(super) fn recognize(&mut self, p: &Node, x: Src, fail: &mut Miss) -> Check<()> {
        let rule = self
            .facts
            .rules
            .get(p)
            .and_then(Option::as_ref)
            .ok_or_else(|| unsupported(p))?;
        let id = self.p.rules.len() as u32;
        self.p.rules.push(rule.clone());
        let hit = self.produce(self.top, Instr::Recognize(self.top, x, id));
        fail.sites.push(self.emit(Instr::Unless(hit, 0)));
        for name in &rule.names {
            self.bind(name, Src::Local(self.top));
            self.top += 1;
        }
        Ok(())
    }
}
