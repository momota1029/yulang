//! Higher-order providers for WindowByteHigher. Slots hold the real values
//! returned by the VM, even when the output format exposes just a tag.
//! The report contains their producing code, bindings and budgets.
mod examples;
mod report;

use super::{
    tests::replay::{DIMS, encode},
    *,
};

#[test]
fn compare_constructed_inputs() {
    let mut cases = report::Cases::new();
    examples::ordinary(&mut cases);
    examples::continuations(&mut cases);
    examples::routing(&mut cases);
    examples::rejections(&mut cases);
    cases.finish();
}

enum Source<'p> {
    Word(Word),
    External(Word),
    Abort,
    Delay(&'p Program, Vec<usize>),
    Result(&'p Program, Vec<usize>, usize),
    Payload(&'p Program, Vec<usize>, usize),
}

#[derive(Clone, Copy)]
enum Input {
    Answer(usize),
    Result(usize),
    Payload(usize),
    Resume(usize),
}

type Turn = (usize, Option<Input>);

struct Trial<'p> {
    sources: Vec<Source<'p>>,
    program: &'p Program,
    bindings: Vec<usize>,
    turns: Vec<Turn>,
}

struct Observation {
    output: String,
    continues: bool,
    fetches: u128,
    exchange: bool,
}

#[derive(Default)]
struct Report {
    providers: Vec<(String, u128)>,
    body: Option<Vec<Observation>>,
}

enum Slot<'p> {
    Value(Item<'p>),
    Delay(Job<'p>),
}

impl<'p> Slot<'p> {
    fn job(&self) -> Job<'p> {
        match self {
            Self::Value(v) => Job::value(v.clone()),
            Self::Delay(x) => x.clone(),
        }
    }

    fn value(&self) -> Option<Item<'p>> {
        match self {
            Self::Value(v) => Some(v.clone()),
            Self::Delay(_) => None,
        }
    }
}

// The latest slot is zero. A delayed job gets exactly these bindings,
// without adding the globals of its eventual caller.
fn get<'a, 'p>(slots: &'a [Slot<'p>], i: usize) -> Option<&'a Slot<'p>> {
    slots.get(slots.len().checked_sub(i)?.checked_sub(1)?)
}

fn bindings<'p>(slots: &[Slot<'p>], indices: &[usize]) -> Option<Vec<Job<'p>>> {
    indices
        .iter()
        .map(|&i| get(slots, i).map(Slot::job))
        .collect()
}

fn input<'p>(slots: &[Slot<'p>], i: Option<Input>) -> Option<Option<Feed<'p>>> {
    Some(match i {
        None => None,
        Some(Input::Answer(i)) => Some(Feed::Answer(get(slots, i)?.value()?)),
        Some(Input::Result(i)) => Some(Feed::CallResult(get(slots, i)?.job())),
        Some(Input::Payload(i)) => Some(Feed::CallPayload(get(slots, i)?.job())),
        Some(Input::Resume(i)) => Some(Feed::CallResume(get(slots, i)?.job())),
    })
}

// The dense observation alone cannot detect a redundant stored zero.
fn observed(h: &Pulse<'_>) -> String {
    if let Pulse::Request(r) = h {
        use num_traits::Zero;
        assert!(r.occurrence.weights().values().all(|n| !n.is_zero()));
    }
    measure::output(h, DIMS)
}

impl<'p> Source<'p> {
    fn make(&self, vm: &Runtime<'p>, slots: &[Slot<'p>], log: &mut Report) -> Option<Slot<'p>> {
        Some(match self {
            Self::Word(w) => Slot::Value(Item::word(w.clone())),
            Self::External(w) => Slot::Value(Item::external(w.clone())),
            Self::Abort => Slot::Value(Item::abort()),
            Self::Delay(p, indices) => Slot::Delay(vm.job(p, bindings(slots, indices)?)),
            Self::Result(p, indices, extra) | Self::Payload(p, indices, extra) => {
                let initial = vm.start(p, bindings(slots, indices)?);
                let (pulse, reads) = vm.drive_counted(initial, *extra);
                log.providers.push((observed(&pulse), reads));
                match (self, pulse) {
                    (Self::Result(..), Pulse::Done(v)) => Slot::Value(v),
                    (Self::Payload(..), Pulse::Request(r)) => Slot::Value(r.payload),
                    _ => return None,
                }
            }
        })
    }
}

impl<'p> Trial<'p> {
    fn record(&self, vm: &Runtime<'p>) -> Report {
        let mut log = Report::default();
        log.body = self.run(vm, &mut log);
        log
    }

    fn run(&self, vm: &Runtime<'p>, log: &mut Report) -> Option<Vec<Observation>> {
        let mut slots = Vec::new();
        for src in &self.sources {
            let slot = src.make(vm, &slots, log)?;
            slots.push(slot);
        }
        let mut state = vm.start(self.program, bindings(&slots, &self.bindings)?);
        // Validate slot references before any turn, even ones never reached.
        let turns = self
            .turns
            .iter()
            .map(|&(extra, i)| Some((extra, input(&slots, i)?)))
            .collect::<Option<Vec<_>>>()?;
        let mut body = Vec::new();
        for (extra, input) in turns {
            let (h, fetches) = vm.drive_counted(state, extra);
            let output = observed(&h);
            let (next, exchange) = match input {
                Some(f) => vm.exchange(&h, f),
                None => match h {
                    Pulse::Step(s) => (Some(s), false),
                    _ => (None, false),
                },
            };
            body.push(Observation {
                output,
                continues: next.is_some(),
                fetches,
                exchange,
            });
            let Some(s) = next else { break };
            state = s;
        }
        Some(body)
    }
}
