//! RegisterCalls.checks_crossing and checks_stages. These handles
//! have no representation outside a checked block. In particular,
//! invoking one can never search the evidence stack or capture a packet.
use super::*;

impl<'a> Body<'a> {
    pub(super) fn import(&mut self, mut v: &'a V) -> Option<Word> {
        // A crossing does not change a number. A function behind one
        // may be observed only by a call that itself passes the check.
        while let V::Crossed(pair, _) = v {
            v = &pair.1;
        }
        Some(match v {
            V::Minimum(b) => Word::Minimum(*b),
            V::Width(bound, tag) => Word::Width(*bound, *tag),
            V::Unit => Word::Unit,
            V::Function(id) => Word::Function(*id),
            V::Closure(_, f) if f.guard.is_some() => return None,
            V::Closure(..) | V::Partial(_) | V::Struct(..) | V::Record(..) => {
                let i = u32::try_from(self.borrowed.len()).ok()?;
                self.borrowed.push(v);
                Word::Borrowed(i)
            }
            v => Word::number(v)?,
        })
    }

    #[inline]
    pub(super) fn captured(&mut self, owner: Word, stack: &Stack, slot: usize) -> Option<Word> {
        match owner {
            Word::Unit => self.import(self.up.get(slot)?),
            Word::Borrowed(i) => {
                let V::Closure(_, f) = self.borrowed[i as usize] else {
                    return None;
                };
                self.import(f.captures.get(slot)?)
            }
            Word::Closure(_, env) if slot < env.count as usize => {
                stack.captures.get(env.first as usize + slot).copied()
            }
            _ => None,
        }
    }

    // All accepted entries have strict parameters, even if the
    // instruction was emitted before the callee was known.
    #[inline]
    pub(super) fn entry(&self, stack: &Stack, mut target: Word) -> Option<&'a Function> {
        if let Word::Partial(args) = target {
            target = stack.captures[args.first as usize];
        }
        let id = match target {
            Word::Function(id) | Word::Closure(id, _) => id,
            Word::Borrowed(i) => match self.borrowed[i as usize] {
                V::Partial(part) => part.callee.function()?,
                f => f.function()?,
            },
            _ => return None,
        };
        Some(&self.p.functions[id as usize])
    }

    // V::widen on an arrow wraps the value. Its own code performs
    // conversions at each application, including after a partial call.
    pub(super) fn adapter(&self, stack: &mut Stack, id: u32, target: Word) -> Option<Word> {
        self.entry(stack, target)?;
        let first = u32::try_from(stack.captures.len()).ok()?;
        stack.captures.push(target);
        Some(Word::Closure(id, Args { first, count: 1 }))
    }

    pub(super) fn prefix(
        &mut self,
        stack: &Stack,
        target: Word,
        actuals: &mut [Word; 4],
    ) -> Option<(Word, usize)> {
        match target {
            Word::Partial(args) => {
                let first = args.first as usize;
                let n = args.count as usize;
                actuals[..n].copy_from_slice(&stack.captures[first + 1..first + 1 + n]);
                Some((stack.captures[first], n))
            }
            Word::Borrowed(i) if let V::Partial(part) = self.borrowed[i as usize] => {
                for (dst, value) in actuals
                    .get_mut(..part.args.len())?
                    .iter_mut()
                    .zip(&part.args)
                {
                    *dst = Word::number(value)?;
                }
                Some((self.import(&part.callee)?, part.args.len()))
            }
            _ => Some((target, 0)),
        }
    }
}

impl Stack {
    // Flatten each prefix so applying the next argument needs a
    // single indexed read, regardless of how many stages preceded it.
    pub(super) fn partial(&mut self, f: Word, args: &[Word]) -> Option<Word> {
        let first = u32::try_from(self.captures.len()).ok()?;
        self.captures.push(f);
        self.captures.extend_from_slice(args);
        Some(Word::Partial(Args {
            first,
            count: args.len() as u32,
        }))
    }
}
