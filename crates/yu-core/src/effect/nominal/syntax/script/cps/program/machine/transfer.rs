//! A linear transfer leaves the running part of the computation where
//! it is. Rebuild the handler's arguments in parallel, refresh its
//! installation and deliver the answer at the original send.
use super::*;
use linear::{Input, Transfer};
use smallvec::SmallVec;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn transfer(
        &mut self,
        t: &Transfer,
        i: usize,
        at: Origin,
        width: u32,
        dest: u32,
        payload: &V,
    ) -> bool {
        let height = at.base + width as usize;
        if self.base < height
            || at.calls == 0
            || !self
                .calls
                .get(at.calls)
                .is_some_and(|r| r.leaves(self.p, width))
        {
            return false;
        }
        let protected = !matches!(self.p.permissions[t.grant], Permission::Glob);
        if protected && !self.can_extend(i, t.grant) {
            return false;
        }
        if self.marks[i + 1..].iter().any(|m| match m {
            Mark::Handler { at: inner, .. } | Mark::Join { at: inner, .. } => {
                inner.base < height || inner.calls <= at.calls
            }
            Mark::State { position, .. } => *position < height,
            _ => false,
        }) {
            return false;
        }
        // No writes to machine state before every operand is available.
        let Some((args, reply)) = self.prepare(t, at.base, payload) else {
            return false;
        };
        if protected {
            self.activation += 1;
            self.boundaries += 2;
            self.crossings += 1;
            if let Permission::Only(parents) = &self.p.permissions[t.grant] {
                for &parent in parents {
                    self.allowed[parent as usize] += 1;
                }
            }
            self.calls[at.calls - 1].boundaries += 1;
            self.calls[at.calls].boundaries += 1;
            if let Mark::Activate(_, n) = &mut self.marks[i - 1] {
                *n += 1;
            }
            if let Mark::Cross(_, n, _) = &mut self.marks[i + 1] {
                *n += 1;
            }
        }
        if TRACE {
            self.report.in_place += 1;
            self.report.calls += 2;
            self.report.tails += 1;
            self.report.resumes += 1;
            self.report.tail_resumes += 1;
        }
        self.serial += 1;
        if let Mark::Handler { installation, .. } = &mut self.marks[i] {
            *installation = self.serial;
        }
        for (slot, v) in self.regs[at.base + 1..height].iter_mut().zip(args) {
            *slot = v;
        }
        self.write(dest, reply);
        true
    }

    fn can_extend(&self, i: usize, grant: usize) -> bool {
        if i == 0 {
            return false;
        }
        matches!(self.marks[i-1],Mark::Activate(first,len) if first+len==self.activation+1)
            && matches!(self.marks.get(i+1),Some(&Mark::Cross(Transport{edge:Crossing::Guard(id),grant:g},len,1))
                if g==grant && id+len==self.activation+1)
    }

    fn prepare(&self, t: &Transfer, base: usize, payload: &V) -> Option<(SmallVec<[V; 4]>, V)> {
        let mut temps = SmallVec::<[V; 4]>::new();
        let get = |x, temps: &[V]| match x {
            Input::Temporary(i) => Some(temps[i].clone()),
            Input::Owner(src) => self.read_at(base, src).ok(),
            Input::Payload => Some(payload.clone()),
        };
        for &(op, x, y) in &t.operations {
            let v = value::binary(op, get(x, &temps)?, get(y, &temps)?).ok()?;
            temps.push(v);
        }
        let mut args = SmallVec::new();
        for &x in &t.args {
            let v = get(x, &temps)?;
            // A mobile argument might install another protection.
            if v.mobile() {
                return None;
            }
            args.push(v);
        }
        Some((args, get(t.reply, &temps)?))
    }
}
