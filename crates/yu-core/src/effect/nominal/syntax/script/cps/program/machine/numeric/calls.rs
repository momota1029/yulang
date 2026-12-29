//! Private call windows for an acyclic scalar computation. A local
//! environment lasts at least until the call that created it returns.
//! No register here can escape into an observable closure or packet.
use super::*;

pub(in super::super) struct Stack {
    pub(super) cache: plans::Cache,
    pub(in super::super) specialized: bool,
    pub(super) reals: real::Slots,
    pub(in super::super) plans: usize,
    pub(super) frames: Vec<Frame>,
    pub(super) captures: Vec<Word>,
    pub(in super::super) calls: usize,
    pub(in super::super) tails: usize,
}

impl Default for Stack {
    fn default() -> Self {
        Self {
            cache: Default::default(),
            specialized: false,
            reals: [0; real::SLOTS],
            plans: 0,
            frames: Vec::new(),
            captures: Vec::new(),
            calls: 0,
            tails: 0,
        }
    }
}

pub(super) struct Frame {
    pub(super) base: usize,
    pub(super) pc: usize,
    pub(super) keep: usize,
    pub(super) borrowed: usize,
}

impl Stack {
    // The traversal has not been interrupted since this successful
    // step. Only the input slots of the verified environment are read.
    pub(in super::super) fn verified(
        &self,
        id: u32,
    ) -> Option<(&real::Guarded, &[Word; real::SLOTS])> {
        self.specialized.then(|| self.cache.verified(id))?
    }

    pub(super) fn begin(&mut self) {
        self.frames.clear();
        self.captures.clear();
        self.calls = 0;
        self.tails = 0;
        self.plans = 0;
        self.specialized = false;
    }

    pub(super) fn real<'a, const TRACE: bool>(
        &mut self,
        p: &Program,
        f: &'a Function,
        args: &[Word],
        nested: bool,
    ) -> Option<&'a real::Plan> {
        for (i, &arg) in args.iter().enumerate() {
            let Word::Float(bits) = arg else { return None };
            self.reals[i] = bits;
        }
        let plan = real::Plan::get(p, f)?;
        if nested && plan.tuple {
            return None;
        }
        let (calls, tails) = plan.evaluate::<TRACE>(&mut self.reals);
        if TRACE {
            self.calls += calls;
            self.tails += tails;
            self.plans += 1;
        }
        Some(plan)
    }
}

impl Body<'_> {
    // RegisterCalls.local_capture. A freshly closed function can be
    // called more than once. Only addresses into this private pool are
    // retained, never borrowed pointers into a reallocating vector.
    pub(super) fn close(
        &mut self,
        stack: &mut Stack,
        locals: &[Word],
        target: Word,
        inputs: Args,
    ) -> Option<Word> {
        let first = u32::try_from(stack.captures.len()).ok()?;
        let (id, prefix) = match target {
            Word::Function(id) => (id, 0),
            Word::Closure(id, up) => {
                // RegisterCalls.local_width_slots. The original environment
                // can still be read at a later call with different widths.
                let count = self.p.functions[id as usize].lexical;
                if count > up.count as usize {
                    return None;
                }
                let start = up.first as usize;
                stack.captures.extend_from_within(start..start + count);
                (id, count as u32)
            }
            _ => return None,
        };
        if !self.p.functions[id as usize].numeric {
            return None;
        }
        for &src in inputs.slice(self.p) {
            let v = self.read(locals, stack, src)?;
            stack.captures.push(v);
        }
        Some(Word::Closure(
            id,
            Args {
                first,
                count: prefix.checked_add(inputs.count)?,
            },
        ))
    }
}

impl Body<'_> {
    #[inline]
    pub(super) fn frame(&self, base: usize, pc: usize, stack: &Stack) -> Frame {
        Frame {
            base,
            pc: pc + 1,
            keep: stack.captures.len(),
            borrowed: self.borrowed.len(),
        }
    }

    #[inline]
    pub(super) fn push<const TRACE: bool>(
        &mut self,
        words: &mut Vec<Word>,
        stack: &mut Stack,
        frame: Frame,
        dest: u32,
        target: Word,
        args: Args,
        tail: bool,
    ) -> Option<(usize, usize)> {
        let locals = &words[frame.base..];
        let f = self.entry(stack, target)?;
        if !f.numeric || stack.frames.len() >= self.p.functions.len() {
            return None;
        }
        // Snapshot the prefix and all new arguments before writing
        // the destination. Failed attempts never consume the caller.
        let mut actuals = [Word::Unit; 4];
        let (target, n) = self.prefix(stack, target, &mut actuals)?;
        let count = n + args.count as usize;
        if count > f.arity {
            return None;
        }
        for (dst, &src) in actuals[n..count].iter_mut().zip(args.slice(self.p)) {
            *dst = self.read(locals, stack, src)?.result()?;
        }
        let base = frame.base + dest as usize;
        words.truncate(base);
        if count < f.arity {
            words.push(stack.partial(target, &actuals[..count])?);
            return Some((frame.base, frame.pc));
        }
        if TRACE {
            stack.calls += 1;
            stack.tails += usize::from(tail);
        }
        if let Some(plan) = stack.real::<TRACE>(self.p, f, &actuals[..f.arity], true) {
            words.push(Word::Float(stack.reals[plan.outputs[0] as usize]));
            return Some((frame.base, frame.pc));
        }
        stack.frames.push(frame);
        words.push(target);
        words.extend_from_slice(&actuals[..f.arity]);
        Some((base, f.pc))
    }
}
