//! List patterns use the length and comparison only to branch. A
//! suspended guard must still see the original list in its own slot.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    #[inline]
    pub(super) fn list_case(&mut self, dst: u32, src: Src, test: ListTest, miss: usize) -> Run<()> {
        let temp;
        let input = match src {
            Src::Local(i) => &self.regs[self.base + i as usize],
            _ => {
                temp = self.read(src)?;
                &temp
            }
        };
        let n = input.len()?;
        if n > i64::MAX as usize {
            return Err(Invalid);
        }
        let matched = match test {
            ListTest::Exact(size) => n == size as usize,
            ListTest::AtLeast(size) => n >= size as usize,
            ListTest::HeadTail => n != 0,
        };
        let split = if matched {
            matches!(test, ListTest::HeadTail)
        } else {
            self.pc = miss;
            // PatternList.combine. Only the same local and the same
            // destination window can share the failed empty test.
            if matches!(test, ListTest::Exact(0))
                && matches!(src, Src::Local(_))
                && matches!(self.p.code.get(miss),
                    Some(&Instr::ListCase(d, x, ListTest::HeadTail, _)) if d == dst && x == src)
            {
                self.pc += 1;
                true
            } else {
                false
            }
        };
        if split {
            let head = input.at(0)?;
            let tail = match input {
                // Even a one-element continuation list must release
                // the hidden element when the visible tail is empty.
                V::List(..) | V::ShotList(_) if n == 1 => V::Empty,
                V::List(skip, seq) if *skip < u32::MAX => V::List(*skip + 1, seq.clone()),
                _ => input.project(&Projection::Rest(1, 0))?,
            };
            self.regs.truncate(self.base + dst as usize);
            self.regs.extend([head, tail]);
        } else {
            self.regs.truncate(self.base + dst as usize);
        }
        Ok(())
    }
}
