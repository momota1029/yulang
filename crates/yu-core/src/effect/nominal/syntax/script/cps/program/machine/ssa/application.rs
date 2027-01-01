//! Application may transfer to a function or a suspended argument.
//! Both forms use the original successor as the return address.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    #[inline(always)]
    pub(super) fn apply_block(
        &mut self,
        dest: u32,
        function: Src,
        args: Args,
        mode: CallMode,
    ) -> Run<()> {
        let CallMode { tail, edge } = mode;

        // A register can hold the same closed function as a
        // literal call target. Closures and transported functions
        // still enter via call.
        let callee = self.consume(function)?;
        if let V::Function(id) = callee
            && edge == Edge::Ordinary
            && let f = &self.p.functions[id as usize]
            && f.arity == args.count as usize
            && let Some(target) = self.strict_target(id, f, tail)
            && self.used <= self.depth
            && self.calls.last().is_none_or(|r| r.root != SCALAR)
        {
            if f.numeric && self.numeric(dest, id, &[], args, tail).is_some() {
                if TRACE {
                    self.report.strict_calls += 1;
                }
                return Ok(());
            }
            match *args.slice(self.p) {
                [x] => {
                    let x = self.consume(x)?;
                    self.strict(dest, id, target, [x], tail)?;
                }
                [x, y] => {
                    let xs = [self.consume(x)?, self.consume(y)?];
                    self.strict(dest, id, target, xs, tail)?;
                }
                [x, y, z] => {
                    let xs = [self.consume(x)?, self.consume(y)?, self.consume(z)?];
                    self.strict(dest, id, target, xs, tail)?;
                }
                [x, y, z, w] => {
                    let xs = [
                        self.consume(x)?,
                        self.consume(y)?,
                        self.consume(z)?,
                        self.consume(w)?,
                    ];
                    self.strict(dest, id, target, xs, tail)?;
                }
                _ => unreachable!("strict arity"),
            }
            return Ok(());
        }
        self.call(dest, callee, args, mode)
    }

    #[inline(always)]
    pub(super) fn pass_argument(&mut self, dst: u32, f: Src, x: Src, ready: bool) -> Run<()> {
        let callee = self.read(f)?;
        let value = self.consume(x)?;
        if !TRACE
            && !self.debugging
            && ready
            && let Some((result, resume)) = self.adjacent_application(dst, f, &callee, &value)
        {
            #[cfg(test)]
            {
                self.report.strict_calls += 1;
            }
            self.write(dst, result);
            self.pc = resume;
            return Ok(());
        }
        let delayed = callee.delayed(self.p);
        drop(callee);
        match (delayed, ready) {
            (true, true) => self.write(dst, V::Ready(Rc::new(value))),
            (false, false) => self.call(dst, value, Args::default(), CallMode::default())?,
            _ => self.write(dst, value),
        }

        Ok(())
    }
}
