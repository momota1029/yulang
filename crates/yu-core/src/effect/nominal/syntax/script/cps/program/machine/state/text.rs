//! Retire a text cell only when its replacement is certain. As with a
//! list append, a saved value, alias or resumption still owns its copy.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    fn text_target(&self, dst: u32) -> Option<(usize, SmallVec<[V; 2]>)> {
        if self.debugging {
            return None;
        }
        let mut extra = SmallVec::new();
        for instr in self.p.code.get(self.pc..)?.iter().take(8) {
            match *instr {
                // After the first addition, only the result and the
                // registers below it exist. Do not speculate across a
                // call, a read of mutable state or any partial operation.
                Instr::Binary(d, Arithmetic::Add, Src::Local(i) | Src::Take(i), src)
                    if d == dst && i == dst =>
                {
                    match src {
                        Src::Const(_) => (),
                        Src::Local(k) if k < dst => (),
                        _ => return None,
                    }
                    let part = self.read(src).ok()?;
                    part.text().ok()?;
                    extra.push(part);
                }
                Instr::Store(r, Src::Local(i), path)
                    if i == dst && self.p.updates.get(path as usize)?.is_empty() =>
                {
                    match r {
                        Src::Local(k) if k < dst => (),
                        Src::Up(_) if dst > 0 => (),
                        Src::Global(_) => (),
                        _ => return None,
                    }
                    let cell = self.cell(r).ok()?;
                    if cell >= self.base + dst as usize {
                        return None;
                    }
                    self.regs[cell].text().ok()?;
                    return Some((cell, extra));
                }
                _ => return None,
            }
        }
        None
    }

    pub(in super::super) fn append_text(&mut self, dst: u32, left: V, right: V) -> Run<()> {
        let target = self.text_target(dst);
        self.regs.truncate(self.base + dst as usize);
        let result = if let Some((i, suffix)) = target {
            self.regs[i] = V::Unit;
            let result = left.join_text(right, &suffix)?;
            self.regs[i] = result.clone();
            self.pc += 1 + suffix.len();
            result
        } else {
            left.join_text(right, &[])?
        };
        self.write(dst, result);
        Ok(())
    }
}
