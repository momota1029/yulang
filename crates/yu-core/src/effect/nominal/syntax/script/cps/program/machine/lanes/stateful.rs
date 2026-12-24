//! Integer range bodies at Bounds. Every commit corresponds to a normal
//! Leave from the loop's handler. On any other path the Step, its current
//! index and all input cells are a complete restart point (RegisterLoops.resume).
use super::*;
use real::IntegerDivision;
use smallvec::SmallVec;

mod lower;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod native;
mod portable;

const ITEM: Slot = 0;
const PRIMITIVES: Slot = 1;
type Bank = [i64; real::SLOTS];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Cell(Src),
    Value(Src),
}

#[derive(Clone, Copy)]
enum Repr {
    Word(Kind),
    Vector(Kind),
}

#[derive(Clone, Copy)]
struct Input {
    place: Place,
    kind: Kind,
    slot: Slot,
}

#[derive(Clone, Copy)]
struct Vector {
    place: Place,
    kind: Kind,
    written: bool,
}

#[derive(Clone, Copy)]
enum Op {
    Binary(Slot, Arithmetic, Slot, Slot),
    Division(Slot, IntegerDivision, Slot, Slot),
    Not(Slot, Slot),
    Lookup(Slot, Slot),
    Unless(Slot, u16),
    Commit(u16),
    Stop,
}

// All right-hand sides are already computed, but assignments including
// swaps still refer to the input bank. Publish them simultaneously.
struct Exit {
    writes: SmallVec<[(Slot, Slot); MAX_FIELDS]>,
    indexed: Option<(Slot, Slot)>,
    calls: usize,
}

struct Plan {
    inputs: Vec<Input>,
    vector: Option<Vector>,
    literals: Vec<(Slot, i64)>,
    code: Vec<Op>,
    exits: Vec<Exit>,
}

struct Runner {
    plan: Plan,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    site: native::Site,
}

impl Runner {
    fn new(plan: Plan) -> Self {
        Self {
            plan,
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
                let plan = lower::build(m.p, pc + 2, item, end, &|key| m.representation(key));
                self.sites.push((pc, plan.map(Runner::new)));
                i
            }
            _ => return None,
        };
        self.sites[i].1.as_mut()
    }
}

enum Memory<'a> {
    Read(&'a [i64]),
    Write(&'a mut [i64]),
}

impl Memory<'_> {
    fn view(&self) -> &[i64] {
        match self {
            Self::Read(xs) => xs,
            Self::Write(xs) => xs,
        }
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
            slots: [0; real::SLOTS],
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
            let kind = Kind::of(word)?;
            return (kind != Kind::Real).then_some(Repr::Word(kind));
        }
        match Source::from(self.regs.get(self.location(place)?)?)?.0 {
            Source::Bits(_) => Some(Repr::Vector(Kind::Bit)),
            Source::Words(_) => Some(Repr::Vector(Kind::Int)),
            _ => None,
        }
    }

    pub(in super::super) fn local_range(
        &mut self,
        span: &value::Interval,
        position: u32,
        item: u32,
        exit: usize,
    ) {
        let pos = self.base + position as usize;
        if !matches!(self.regs.get(pos), Some(V::Small(0))) {
            return;
        }
        let Some(mut window) = Window::new(span) else {
            return;
        };
        let mut engine = self.lanes.take().unwrap_or_default();
        let result = engine
            .local
            .runner(self, item, exit - 2)
            .and_then(|runner| self.run_local(runner, &mut window));
        self.lanes = Some(engine);
        let Some(done) = result else {
            return;
        };
        if TRACE {
            let calls = window.slots[PRIMITIVES as usize] as usize;
            self.report.calls += calls;
            self.report.primitives += calls;
            self.report.local_steps += done;
        }
        self.serial += done;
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
    }

    fn run_local(&mut self, runner: &mut Runner, window: &mut Window) -> Option<usize> {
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

        // No fallible binding or guard remains after invoking the runner.
        let memory = match plan.vector {
            None => Memory::Read(&[]),
            Some(v) => {
                let i = self.location(v.place)?;
                if cells.iter().any(|&(p, ..)| p == i) {
                    return None;
                }
                if v.written {
                    if !matches!(v.place, Place::Cell(_)) {
                        return None;
                    }
                    Memory::Write(self.regs.get_mut(i)?.writable_words(v.kind.base())?)
                } else {
                    Memory::Read(match (v.kind, Source::from(self.regs.get(i)?)?.0) {
                        (Kind::Int, Source::Words(xs)) | (Kind::Bit, Source::Bits(xs)) => xs,
                        _ => return None,
                    })
                }
            }
        };
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        let done = runner.site.run::<TRACE>(plan, window, memory, self.report);
        #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
        let done = portable::run::<TRACE>(plan, window, memory);
        if done != 0 {
            for (index, slot, kind) in cells {
                self.regs[index] = kind.unpack(window.slots[slot as usize]).expand();
            }
        }
        Some(done)
    }
}
