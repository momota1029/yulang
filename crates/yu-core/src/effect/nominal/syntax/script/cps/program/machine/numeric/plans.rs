//! The successful entry is the unit of specialization. A plan lives
//! in one machine, and checks all dynamic inputs on every invocation.
use super::*;
use real::{Guarded, Op, inputs::Kind};

#[derive(Default)]
pub(super) struct Cache {
    unplanned: Vec<u8>,
    entries: Vec<State>,
    values: Option<Box<[Word; real::SLOTS]>>,
}

#[derive(Default)]
struct State {
    recent: Option<Box<Guarded>>,
    other: Option<Box<Guarded>>,
}

impl Cache {
    pub(super) fn verified(&self, id: u32) -> Option<(&Guarded, &[Word; real::SLOTS])> {
        Some((
            self.entries.get(id as usize)?.recent.as_deref()?,
            self.values.as_deref()?,
        ))
    }

    pub(super) fn observe<const TRACE: bool>(&mut self, p: &Program, id: u32, up: &[V]) {
        // A short traversal in a large imported module needs counters
        // only. Allocate plan slots on the first successful lowering.
        if self.unplanned.is_empty() {
            self.unplanned = vec![0; p.functions.len()];
        }
        let count = &mut self.unplanned[id as usize];
        // Do not spend the cost of numbering two arms on cold calls
        // or retry indefinitely on unsupported and changing inputs.
        const WARM: u8 = 16;
        if *count == 2 * WARM {
            return;
        }
        *count += 1;
        if count.is_multiple_of(WARM)
            && let Some(plan) = real::specialize::<TRACE>(p, &p.functions[id as usize], up)
        {
            if self.entries.is_empty() {
                self.entries.resize_with(p.functions.len(), State::default);
            }
            let state = &mut self.entries[id as usize];
            state.other = state.recent.replace(Box::new(plan));
            self.values
                .get_or_insert_with(|| Box::new([Word::Unit; real::SLOTS]));
        }
    }

    #[inline]
    pub(super) fn run<const TRACE: bool>(
        &mut self,
        p: &Program,
        id: u32,
        up: &[V],
        args: &[Word],
    ) -> Option<(Word, usize, usize)> {
        let state = self.entries.get_mut(id as usize)?;
        let plan = state.recent.as_deref()?;
        let values = self.values.as_deref_mut()?;
        values[..args.len()].copy_from_slice(args);
        if let Some(result) = plan.execute::<TRACE>(p, up, values) {
            return Some(result);
        }
        // Operand numbers for temporaries start after the arguments.
        // A failed guard or operation leaves those arguments intact.
        let result = state.other.as_deref()?.execute::<TRACE>(p, up, values)?;
        std::mem::swap(&mut state.recent, &mut state.other);
        Some(result)
    }

    // Only the traversal that just validated this plan may continue here.
    // Every capture has its own operand number, disjoint from the
    // arguments and from all results, including branch joins.
    pub(super) fn repeat<const TRACE: bool, const N: usize>(
        &mut self,
        id: u32,
        args: [Word; N],
    ) -> Option<(Word, usize, usize)> {
        let plan = self.entries.get(id as usize)?.recent.as_deref()?;
        let values = self.values.as_deref_mut()?;
        values[..N].copy_from_slice(&args);
        plan.evaluate::<TRACE>(values)
    }
}

impl Guarded {
    fn execute<const TRACE: bool>(
        &self,
        p: &Program,
        up: &[V],
        values: &mut [Word; real::SLOTS],
    ) -> Option<(Word, usize, usize)> {
        self.bind(p, up, values)?;
        self.evaluate::<TRACE>(values)
    }

    pub(in super::super) fn bind(
        &self,
        p: &Program,
        up: &[V],
        values: &mut [Word; real::SLOTS],
    ) -> Option<()> {
        let mut borrowed = [&V::Unit; real::inputs::LIMIT];
        for (i, input) in self.inputs.iter().enumerate() {
            let v = input.path.read(p, up, &borrowed[..i])?;
            match input.kind {
                Kind::Callable(id) if v.function() == Some(id) => (),
                Kind::Prefix(n) if matches!(v, V::Partial(part) if part.args.len() == n as usize) => {
                    ()
                }
                Kind::Product if matches!(v, V::Record(..) | V::Struct(..)) => (),
                Kind::Value(dst) => values[dst as usize] = Word::number(v)?,
                Kind::Width(tag) if matches!(v, V::Width(_, current) if *current == tag) => (),
                _ => return None,
            }
            borrowed[i] = v;
        }
        Some(())
    }

    fn evaluate<const TRACE: bool>(
        &self,
        values: &mut [Word; real::SLOTS],
    ) -> Option<(Word, usize, usize)> {
        let (mut calls, mut tails) = (0, 0);
        let mut pc = 0;
        while let Some(&op) = self.code.ops.get(pc) {
            pc += 1;
            let (dst, value) = match op {
                Op::Literal(dst, bits) => (dst, Word::Float(bits)),
                Op::Integer(dst, n) => (dst, Word::Int(n)),
                Op::Bit(dst, b) => (dst, Word::Bit(b)),
                Op::Binary(dst, op, x, y) => {
                    (dst, values[x as usize].binary(op, values[y as usize])?)
                }
                Op::Not(dst, x) => {
                    let Word::Bit(bit) = values[x as usize] else {
                        return None;
                    };
                    (dst, Word::Bit(!bit))
                }
                Op::Cast(dst, x, base) => (dst, values[x as usize].cast(base)?),
                Op::Copy(dst, x) => (dst, values[x as usize]),
                Op::Unless(x, to) => {
                    let Word::Bit(bit) = values[x as usize] else {
                        return None;
                    };
                    if !bit {
                        pc = to as usize;
                    }
                    continue;
                }
                Op::Jump(to) => {
                    pc = to as usize;
                    continue;
                }
                Op::Call(tail) => {
                    if TRACE {
                        calls += 1;
                        tails += usize::from(tail);
                    }
                    continue;
                }
                // Integer primitives are admitted only in a checked traversal.
                Op::DivideInt(..) | Op::Math(..) | Op::Stop => return None,
            };
            values[dst as usize] = value;
        }
        Some((
            values[self.code.outputs[0] as usize].result()?,
            calls,
            tails,
        ))
    }
}
