//! Private call windows for an acyclic scalar computation. A local
//! environment lasts at least until the call that created it returns.
//! No register here can escape into an observable closure or packet.
use super::*;

pub(in super::super) struct Stack {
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
}

impl Stack {
    pub(super) fn begin(&mut self) {
        self.frames.clear();
        self.captures.clear();
        self.calls = 0;
        self.tails = 0;
        self.plans = 0;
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
        &self,
        stack: &mut Stack,
        locals: &[Word],
        id: u32,
        inputs: Args,
    ) -> Option<Word> {
        if !self.p.functions[id as usize].numeric {
            return None;
        }
        let first = u32::try_from(stack.captures.len()).ok()?;
        for &src in inputs.slice(self.p) {
            let v = self.read(locals, stack, src)?;
            stack.captures.push(v);
        }
        Some(Word::Closure(
            id,
            Args {
                first,
                count: inputs.count,
            },
        ))
    }
}

impl Body<'_> {
    #[inline]
    pub(super) fn captured(&self, owner: Word, stack: &Stack, slot: usize) -> Option<Word> {
        match owner {
            Word::Unit => match self.up.get(slot)? {
                V::Minimum(b) => Some(Word::Minimum(*b)),
                V::Width(bound, tag) => Some(Word::Width(*bound, *tag)),
                V::Unit => Some(Word::Unit),
                v => Word::number(v),
            },
            Word::Closure(_, env) if slot < env.count as usize => {
                stack.captures.get(env.first as usize + slot).copied()
            }
            _ => None,
        }
    }

    pub(super) fn push<const TRACE: bool>(
        &self,
        words: &mut Vec<Word>,
        stack: &mut Stack,
        frame: Frame,
        dest: u32,
        function: Src,
        args: Args,
        tail: bool,
    ) -> Option<(usize, usize)> {
        let locals = &words[frame.base..];
        let target = match function {
            Src::Function(id) => Word::Function(id),
            Src::Local(i) if i > 0 => locals[i as usize],
            _ => return None,
        };
        let id = match target {
            Word::Function(id) | Word::Closure(id, _) => id,
            _ => return None,
        };
        let f = &self.p.functions[id as usize];
        if !f.numeric
            || f.arity != args.count as usize
            || stack.frames.len() >= self.p.functions.len()
        {
            return None;
        }
        // Entry eligibility limits arity. Snapshot arguments before
        // overwriting any of their slots, as for a normal strict call.
        let mut actuals = [Word::Unit; 4];
        for (i, &src) in args.slice(self.p).iter().enumerate() {
            actuals[i] = self.read(locals, stack, src)?.result()?;
        }
        let base = frame.base + dest as usize;
        if TRACE {
            stack.calls += 1;
            stack.tails += usize::from(tail);
        }
        words.truncate(base);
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
