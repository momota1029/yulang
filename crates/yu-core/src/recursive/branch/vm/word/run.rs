//! Scalar calls share the checked image's entry vectors. A tail jump
//! reuses physical space but consumes the same logical depth as a call.
use super::*;

#[cfg(test)]
pub(super) mod replay;

impl Source {
    #[inline]
    fn read(&self, cells: &[Word], stack: &[Word], base: usize) -> Word {
        match self {
            Self::Cell(i) => cells[*i].clone(),
            Self::Local(i) => stack[base + i].clone(),
            Self::Literal(v) => v.clone(),
        }
    }

    // Jump.after_eq. The unfused first read pushes one temporary.
    // A checked Load can refer to it even though Pair elides the push.
    #[inline]
    fn after(
        &self,
        cells: &[Word],
        stack: &[Word],
        base: usize,
        first: &Word,
    ) -> Result<Word, Fault> {
        if let Self::Local(i) = self {
            let at = base + i;
            return match stack.get(at) {
                Some(v) => Ok(v.clone()),
                None if at == stack.len() => Ok(first.clone()),
                None => Err(Fault::Invalid),
            };
        }
        Ok(self.read(cells, stack, base))
    }
}

#[inline]
fn pair(
    cells: &[Word],
    stack: &[Word],
    base: usize,
    x: &Source,
    y: &Source,
    op: Op,
) -> Result<Word, Fault> {
    let x = x.read(cells, stack, base);
    let y = y.after(cells, stack, base, &x)?;
    Word::apply(op, x, y)
}

impl Machine<'_> {
    #[inline]
    pub(super) fn eval(&mut self, i: usize, depth: usize) -> Result<Word, Fault> {
        let code = &self.plan.bodies[i];
        // Initializers with no calls or locals can write a cell without
        // allocating an argument slot or pushing their operands.
        let result = match &code[..] {
            [Cmd::Get(x), Cmd::Return] => Ok(self.read(x)),
            [Cmd::Pair(x, y, op), Cmd::Return] => {
                pair(&self.cells, &[Word::Bit(false)], 0, x, y, *op)
            }
            _ => self.execute(i, Base::Bool as usize, Word::Bit(false), depth),
        };
        #[cfg(test)]
        replay::record(self, i, depth, &result);
        result
    }

    fn read(&self, src: &Source) -> Word {
        src.read(&self.cells, &[Word::Bit(false)], 0)
    }

    pub(in super::super) fn accepts(&self, address: usize) -> bool {
        !self.plan.bodies[address / STRIDE].is_empty()
    }

    // The general VM has charged the call and resolved any nominal dispatch.
    // Each successful return restores the empty operand and frame stacks.
    pub(in super::super) fn call(
        &mut self,
        address: usize,
        arg: Value,
        depth: usize,
    ) -> Option<Exit<Option<Value>>> {
        let tag = match address % STRIDE {
            SWITCH => arg.kind() as usize,
            direct => direct,
        };
        match self.execute(address / STRIDE, tag, Word::pack(arg), depth) {
            Ok(v) => Some(Exit::Return(Some(v.unpack()))),
            Err(Fault::Timeout) => Some(Exit::Return(None)),
            Err(Fault::Abort(msg)) => Some(Exit::Abort(msg)),
            Err(Fault::Invalid) => None,
        }
    }

    fn execute(
        &mut self,
        i: usize,
        tag: usize,
        arg: Word,
        mut depth: usize,
    ) -> Result<Word, Fault> {
        let mut code = self.plan.bodies[i].as_slice();
        let mut entry = self.image.bodies[i].entries[tag]
            .as_ref()
            .ok_or(Fault::Invalid)?;
        let Self {
            cells,
            stack,
            frames,
            ..
        } = self;
        let (mut pc, mut base) = (0, 0);
        stack.push(arg);
        #[cfg(test)]
        let mut dispatches = replay::Counter::default();
        loop {
            #[cfg(test)]
            {
                dispatches.0 += 1;
            }
            let cmd = &code[pc];
            pc += 1;
            match cmd {
                Cmd::Get(x) => stack.push(x.read(cells, stack, base)),
                Cmd::Pair(x, y, op) => {
                    stack.push(pair(cells, stack, base, x, y, *op)?);
                }
                Cmd::Op(op) => {
                    let y = stack.pop().ok_or(Fault::Invalid)?;
                    let x = stack.pop().ok_or(Fault::Invalid)?;
                    stack.push(Word::apply(*op, x, y)?);
                }
                Cmd::Invoke { slot, tail } => {
                    if depth == 1 {
                        return Err(Fault::Timeout);
                    }
                    if *tail {
                        let arg = stack.pop().ok_or(Fault::Invalid)?;
                        stack.truncate(base);
                        stack.push(arg);
                    } else {
                        frames.push(Frame {
                            code,
                            entry,
                            pc,
                            base,
                            depth,
                        });
                        base = stack.len() - 1;
                    }
                    let address = entry.calls[*slot];
                    let body = address / STRIDE;
                    let tag = match address % STRIDE {
                        SWITCH => stack[base].kind() as usize,
                        direct => direct,
                    };
                    code = &self.plan.bodies[body];
                    entry = self.image.bodies[body].entries[tag]
                        .as_ref()
                        .ok_or(Fault::Invalid)?;
                    pc = 0;
                    depth -= 1;
                }
                Cmd::Return => {
                    let result = stack.pop().ok_or(Fault::Invalid)?;
                    stack.truncate(base);
                    let Some(caller) = frames.pop() else {
                        return Ok(result);
                    };
                    stack.push(result);
                    code = caller.code;
                    entry = caller.entry;
                    pc = caller.pc;
                    base = caller.base;
                    depth = caller.depth;
                }
                Cmd::Jump(to) => pc = *to,
                Cmd::Unless(to) => {
                    if !stack.pop().ok_or(Fault::Invalid)?.test()? {
                        pc = *to;
                    }
                }
                Cmd::Cast(to) => {
                    let v = stack.pop().ok_or(Fault::Invalid)?.unpack();
                    stack.push(Word::pack(v.convert(*to).ok_or(Fault::Invalid)?));
                }
                Cmd::Display => {
                    let v = stack.pop().ok_or(Fault::Invalid)?.unpack();
                    stack.push(Word::pack(match v {
                        Value::Text(_) => v,
                        _ => Value::Text(v.to_string().into()),
                    }));
                }
                Cmd::Stop => {
                    let Value::Text(msg) = stack.pop().ok_or(Fault::Invalid)?.unpack() else {
                        return Err(Fault::Invalid);
                    };
                    return Err(Fault::Abort(msg));
                }
            }
        }
    }
}
