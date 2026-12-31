//! Numeric updates over integer ranges at Bounds. Every commit corresponds to a normal
//! Leave from the loop's handler. On any other path the Step, its current
//! index and all input cells are a complete restart point (RegisterLoops.resume).
use super::*;
use real::IntegerDivision;
use smallvec::SmallVec;
use std::num::NonZeroU8;

mod lower;
mod memory;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
use memory::Memory;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod native;
mod portable;
mod rows;

const MAX_ARRAYS: usize = 4;
const ITEM: Slot = 0;
const PRIMITIVES: Slot = 1;
// The compiler still admits only real::SLOTS live words. Cover the full
// byte operand space plus the tail of a row in the interpreter so each
// arithmetic operand and field copy is in bounds by construction.
const BANK_WORDS: usize = Slot::MAX as usize + MAX_ARRAYS;
type Bank = [i64; BANK_WORDS];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Cell(Src),
    Value(Src),
}

impl Place {
    fn immutable(self) -> Option<Src> {
        match self {
            Self::Value(s @ (Src::Global(_) | Src::Up(_) | Src::Const(_))) => Some(s),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Repr {
    Word(Kind),
    Vector(Kind),
    Table(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Input {
    place: Place,
    kind: Kind,
    slot: Slot,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Vector {
    place: Place,
    kind: Kind,
    written: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Predicate {
    WordEqual,
    WordLess,
    RealEqual,
    RealLess,
}

// A comparison may immediately feed its negation and a forward
// branch. Both results still have named destinations on either arm.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Comparison {
    dst: Slot,
    test: Predicate,
    x: Slot,
    y: Slot,
    // Slot zero belongs to the input item, never a destination.
    inverse: Option<NonZeroU8>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Binary(Slot, Kind, Arithmetic, Slot, Slot),
    Division(Slot, IntegerDivision, Slot, Slot),
    Not(Slot, Slot),
    // Keep the wide, forward-only target next to the byte operands.
    // Zero means fall through.
    Compare(Comparison, u16),
    Lookup(Slot, Slot, Slot),
    // Result, read index, write index, new word, old word.
    Forward(Slot, Slot, Slot, Slot, Slot),
    Unless(Slot, u16),
    Commit(u16),
    Stop,
}

// All right-hand sides are already computed, but assignments including
// swaps still refer to the input bank. Publish them simultaneously.
#[derive(Clone, PartialEq, Eq)]
struct Exit {
    writes: SmallVec<[(Slot, Slot); MAX_FIELDS]>,
    indexed: Option<Indexed>,
    rows: Box<[(Slot, rows::Fields)]>,
    calls: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Indexed {
    One(Slot, Slot, Slot),
    Many(Stores),
    Range(Fill),
}

// Ordered stores are part of the plan (and its native cache key).
// Keep the common single store independent of the batch commit path.
const MAX_STORES: usize = 4;
type Store = (Slot, Slot, Slot); // column, index, value

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Stores {
    entries: [Store; MAX_STORES],
    len: u8,
}

impl Stores {
    fn push(&mut self, store: Store) -> Option<()> {
        *self.entries.get_mut(self.len as usize)? = store;
        self.len += 1;
        Some(())
    }

    fn as_slice(&self) -> &[Store] {
        &self.entries[..self.len as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Fill {
    first: Slot,
    end: Slot,
    inclusive: bool,
    stride: Slot,
    column: Slot,
    value: Slot,
    count: Slot,
}

impl Plan {
    fn inner_steps(&self, window: &Window) -> usize {
        self.inner.map_or(0, |i| window.slots[i as usize] as usize)
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Plan {
    inner: Option<Slot>,
    table: Option<rows::Table>,
    inputs: Vec<Input>,
    vectors: SmallVec<[Vector; MAX_ARRAYS]>,
    literals: Vec<(Slot, i64)>,
    code: Vec<Op>,
    exits: Vec<Exit>,
}

struct Runner {
    plan: Plan,
    request: bool,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    site: native::Site,
}

impl Runner {
    fn new(plan: Plan, request: bool) -> Self {
        Self {
            plan,
            request,
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            site: native::Site::default(),
        }
    }
}

#[derive(Default)]
pub(super) struct Cache {
    sites: Vec<(usize, Option<Runner>)>,
}

impl Cache {
    // No values, memory addresses, mutable locations or intervals are
    // cached. At most a bounded number of sites per machine are compiled.
    fn runner<const TRACE: bool>(
        &mut self,
        m: &Machine<'_, TRACE>,
        item: u32,
        end: usize,
    ) -> Option<&mut Runner> {
        let pc = m.pc;
        let i = match self.sites.iter().position(|e| e.0 == pc) {
            Some(i) => i,
            None if self.sites.len() < 32 => {
                let i = self.sites.len();
                let runner = lower::build(m.p, pc + 2, item, end, &|key| m.representation(key));
                self.sites.push((pc, runner));
                i
            }
            _ => return None,
        };
        self.sites[i].1.as_mut()
    }
}

struct Window {
    first: i64,
    len: usize,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    finite: bool,
    slots: Bank,
}

impl Window {
    fn new(span: &value::Interval) -> Option<Self> {
        let first = i64::try_from(&span.first).ok()?;
        let limit = match &span.end {
            Some(end) => i128::from(i64::try_from(end).ok()?) + i128::from(span.inclusive),
            None => i128::from(i64::MAX) + 1,
        };
        // The last item, not just the endpoints, must fit the word
        // representation. A longer (or open) range resumes at the cap.
        let len = usize::try_from((limit - i128::from(first)).min(MAX_CELLS as i128)).ok()?;
        if len == 0 {
            return None;
        }
        Some(Self {
            first,
            len,
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            finite: span.end.is_some(),
            slots: [0; BANK_WORDS],
        })
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    fn location(&self, place: Place) -> Option<usize> {
        match place {
            Place::Cell(r) => self.cell(r).ok(),
            Place::Value(Src::Local(i)) => Some(self.base + i as usize),
            _ => None,
        }
    }

    fn operand(&self, place: Place) -> Option<Word> {
        match place {
            Place::Cell(_) => Word::number(self.regs.get(self.location(place)?)?),
            Place::Value(src) => self.number_operand(src),
        }
    }

    fn representation(&self, place: Place) -> Option<Repr> {
        if let Some(word) = self.operand(place) {
            return Some(Repr::Word(Kind::of(word)?));
        }
        if let Some(x) = place.immutable() {
            return memory::kind(&self.read(x).ok()?).map(Repr::Vector);
        }
        let v = self.regs.get(self.location(place)?)?;
        if let Some(kind) = memory::kind(v) {
            return Some(Repr::Vector(kind));
        }
        if TRACE || self.debugging || !matches!(place, Place::Cell(_)) {
            return None;
        }
        rows::layout(self.p, v).map(Repr::Table)
    }

    pub(in super::super) fn local_range(
        &mut self,
        sequence: &V,
        position: u32,
        item: u32,
        exit: usize,
    ) -> Run<()> {
        let pos = self.base + position as usize;
        if !matches!(self.regs.get(pos), Some(V::Small(0))) {
            return Ok(());
        }
        let V::Range(span) = sequence else {
            return Ok(());
        };
        let try_whole = |m: &mut Self| {
            if TRACE || m.debugging {
                return None;
            }
            // Use the full finite interval, not the capped local window.
            let (Source::Range(start), len) = Source::from(sequence)? else {
                return None;
            };
            m.try_ssa_loop(start, len, item, exit, None)
        };
        let Some(mut window) = Window::new(span) else {
            return try_whole(self).unwrap_or(Ok(()));
        };
        let mut engine = self.lanes.take().unwrap_or_default();
        let runner = engine.local.runner(self, item, exit - 2);
        // Committing even one local item would prevent SSA from running
        // a closed handler across the send and the remaining suffix.
        let first = runner.as_ref().is_some_and(|r| r.request);
        if first && let Some(result) = try_whole(self) {
            self.lanes = Some(engine);
            return result;
        }
        let result = runner.and_then(|r| self.run_local(r, &mut window));
        self.lanes = Some(engine);
        if !first
            && result.is_none_or(|(done, _)| done == 0)
            && let Some(outcome) = try_whole(self)
        {
            return outcome;
        }
        let Some((done, inner)) = result else {
            return Ok(());
        };
        if TRACE {
            let calls = window.slots[PRIMITIVES as usize] as usize;
            self.report.calls += calls;
            self.report.primitives += calls;
        }
        self.report.local_steps += done + inner;
        self.serial += done + inner;
        let complete = span.end.as_ref().is_some_and(|end| {
            let Ok(end) = i64::try_from(end) else {
                return false;
            };
            i128::from(window.first) + done as i128 == i128::from(end) + i128::from(span.inclusive)
        });
        if complete {
            self.pc = exit;
        } else {
            if TRACE {
                self.report.local_stops += 1;
            }
            self.regs[pos] = V::Small(done as i64);
        }
        Ok(())
    }

    fn run_local(&mut self, runner: &mut Runner, window: &mut Window) -> Option<(usize, usize)> {
        let plan = &runner.plan;
        let mut cells: SmallVec<[(usize, Slot, Kind); MAX_FIELDS]> = SmallVec::new();
        for &(i, value) in &plan.literals {
            window.slots[i as usize] = value;
        }
        for &Input { place, kind, slot } in &plan.inputs {
            // Distinct source references can designate the same location
            // on a later call. Do not publish independent versions of it.
            let word = match place {
                Place::Cell(_) => {
                    let i = self.location(place)?;
                    if cells.iter().any(|&(p, ..)| p == i) {
                        return None;
                    }
                    cells.push((i, slot, kind));
                    Word::number(self.regs.get(i)?)?
                }
                Place::Value(src) => self.number_operand(src)?,
            };
            window.slots[slot as usize] = kind.pack(word)?;
        }
        for input in &plan.inputs {
            if let Place::Value(src @ Src::Local(_)) = input.place
                && cells
                    .iter()
                    .any(|&(i, ..)| Some(i) == self.location(Place::Value(src)))
            {
                return None;
            }
        }

        // A table occupies its own column window. It cannot share a
        // cell with the scalar inputs and is validated on every entry.
        let done = if let Some(table) = plan.table {
            let index = self.location(table.place)?;
            if cells.iter().any(|&(i, ..)| i == index) || !plan.vectors.is_empty() {
                return None;
            }
            let done = table.run(self.p, self.regs.get_mut(index)?, plan, window, self.report)?;
            #[cfg(test)]
            {
                self.report.table_steps += done;
            }
            done
        } else {
            // Resolve locations on each invocation. A plan never owns an
            // address, an array length or a copy of a register value.
            let mut indices = SmallVec::<[usize; MAX_ARRAYS]>::new();
            // A global or capture has no mutable register address. Hold the
            // immutable value only for this invocation. A cell sharing its
            // storage detaches on write, preserving all earlier readers.
            let mut saved = SmallVec::<[V; MAX_ARRAYS]>::new();
            for v in &plan.vectors {
                if let Some(src) = v.place.immutable() {
                    saved.push(self.read(src).ok()?);
                    continue;
                }
                let i = self.location(v.place)?;
                if cells.iter().any(|&(p, ..)| p == i) {
                    return None;
                }
                indices.push(i);
            }
            let mut memory = memory::bind(&mut self.regs, &indices, &mut saved, &plan.vectors)?;
            // All cells are now disjoint. Only a complete iteration can
            // publish a write, even if a later iteration has to resume.
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            let done = runner
                .site
                .run::<TRACE>(plan, window, &mut memory, self.report);
            #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
            let done = portable::run::<TRACE>(plan, window, memory.as_mut_slice(), 0..window.len);
            drop(memory);
            done
        };
        if done != 0 {
            for (index, slot, kind) in cells {
                self.regs[index] = kind.unpack(window.slots[slot as usize]).expand();
            }
        }
        Some((done, plan.inner_steps(window)))
    }
}
