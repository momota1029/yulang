//! Loads create a view of a particular cell version, never a permanent
//! reference to a mutable vector. Advance the version even on a conditional
//! store. An older version needs a dominating write to that exact index.
use super::*;

impl<const T: bool> Builder<'_, '_, T> {
    fn array(&mut self, offset: usize) -> Option<usize> {
        if let Some(i) = self.body.arrays.iter().position(|a| a.offset == offset) {
            return Some(i);
        }
        let i = self.body.arrays.len();
        if i >= 16 || !self.m.regs[self.m.base + offset].is_list() {
            return None;
        }
        self.body.arrays.push(memory::Array {
            offset,
            writes: 0,
            pushes: 0,
        });
        self.body.plan.memory += 1;
        Some(i)
    }

    pub(super) fn load(&mut self, k: &Continuation, r: Src) -> Option<Term> {
        let offset = self.location(r)?;
        if self.m.regs[self.m.base + offset].is_list() {
            let i = self.array(offset)?;
            return Some(Term::Array(i, self.body.arrays[i].writes));
        }
        let slot = self.cell(offset)?;
        Some(Term::Value(k.current(self, slot)))
    }

    pub(super) fn current_array(&self, i: usize, version: usize) -> Option<usize> {
        (self.body.arrays.get(i)?.writes == version).then_some(i)
    }

    pub(super) fn store(&mut self, k: &mut Continuation, r: Src, x: Src, path: u32) -> Option<()> {
        let offset = self.location(r)?;
        let value = self.read(k, x)?.id()?;
        match self.p.updates.get(path as usize)?.as_slice() {
            [] => {
                let slot = self.cell(offset)?;
                k.bind(self, slot, value)
            }
            &[PathItem::Index(index)] => {
                let i = self.read(k, index)?.id()?;
                if self.kind(i) != Kind::Int || self.kind(value) != Kind::Int {
                    return None;
                }
                let c = self.array(offset)?;
                let store = self.emit(Kind::Int, Op::Write(c, i, value))?;
                self.body.arrays[c].writes += 1;
                self.available.written(store, self.body.arrays[c].writes);
                Some(())
            }
            _ => None,
        }
    }

    // The new list must immediately replace its own current cell. The
    // temporary result is marked dead, so a later read of it rejects.
    pub(super) fn append(&mut self, dst: u32, left: Term, right: Term, store: Instr) -> Option<()> {
        let (Term::Array(c, version), Term::List(row)) = (left, right) else {
            return None;
        };
        let &[Term::Value(x)] = self.products.get(row)?.as_slice() else {
            return None;
        };
        let Instr::Store(r, Src::Local(out) | Src::Take(out), path) = store else {
            return None;
        };
        if !self.stack.is_empty()
            || self.kind(x) != Kind::Int
            || out != dst
            || !self.p.updates.get(path as usize)?.is_empty()
            || self.location(r)? != self.body.arrays[self.current_array(c, version)?].offset
        {
            return None;
        }
        self.emit(Kind::Int, Op::Push(c, x))?;
        self.body.arrays[c].writes += 1;
        self.body.arrays[c].pushes += 1;
        Some(())
    }

    // The innermost delimiter handles this unaddressed abort directly.
    // There must be no state change to publish from the final iteration.
    pub(super) fn exits_loop(&self, k: &Continuation, pc: usize) -> bool {
        let Some(&Instr::Send(_, key, Src::Unit)) = self.p.code.get(pc) else {
            return false;
        };
        let &[table] = self.handlers.as_slice() else {
            return false;
        };
        let Some(Site::Loop { exit, .. }) = self.body.site else {
            return false;
        };
        self.stack.is_empty()
            && k.versions.is_empty()
            && self.body.arrays.iter().all(|a| a.writes == 0)
            && self.p.ports[key].argument.is_none()
            && self.p.handlers[table]
                .arms
                .iter()
                .find(|a| a.operation == key)
                .is_some_and(|a| a.pc == exit && !a.keep && a.transfer.is_none())
    }
}
