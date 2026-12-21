// Shared by the standalone harness and the opt-in yulang backend.
// All input has passed the standard front end. The CLI never invokes
// the Script oracle or links the benchmark drivers.
mod crossing;
#[cfg(test)]
mod crossing_tests;
#[cfg(test)]
mod differential;
#[cfg(test)]
mod direct_tests;
#[cfg(test)]
mod effectful_tests;
mod elide;
#[cfg(test)]
mod elision_tests;
mod evidence;
mod execute;
#[cfg(test)]
mod fixtures;
#[cfg(test)]
mod known_tests;
mod lower;
#[cfg(test)]
mod multi_tests;
mod route;
#[cfg(test)]
mod selection_tests;
#[cfg(test)]
mod slice_tests;
mod slices;
mod source;
#[cfg(test)]
mod source_tests;
#[cfg(test)]
mod tests;

use crossing::Crossing;
use evidence::{Mode, Weights};
use lower::{Code, Finish};
use slices::Saved;
use std::rc::Rc;
use yu_core::effect::{
    bytecode::{Boundary, Key, Op, Term, Word},
    call::Permission,
    nominal::syntax::script::cps::Primitive,
};
use yu_core::recursive::branch::Value;

#[derive(Clone, Default)]
struct Env(Rc<[(usize, Job)]>);

impl Env {
    fn get(&self, i: usize) -> Result<Job, Stop> {
        self.0
            .binary_search_by_key(&i, |(d, _)| *d)
            .map(|j| self.0[j].1.clone())
            .map_err(|_| Stop::Stuck)
    }

    fn bind(&self, arg: Job) -> Self {
        let rest = self
            .0
            .iter()
            .filter_map(|(i, x)| Some((i.checked_add(1)?, x.clone())));
        Self(std::iter::once((0, arg)).chain(rest).collect())
    }

    fn keep(&self, live: &[usize]) -> Self {
        if live.is_empty() {
            return Self::default();
        }
        if self.0.iter().map(|p| p.0).eq(live.iter().copied()) {
            return self.clone();
        }
        Self::capture(live, |i| self.get(i))
    }

    fn capture(live: &[usize], get: impl Fn(usize) -> Result<Job, Stop>) -> Self {
        Self(
            live.iter()
                .filter_map(|&i| get(i).ok().map(|x| (i, x)))
                .collect(),
        )
    }
}

#[derive(Clone)]
enum Job {
    Replay(Rc<execute::Registers>, V),
    Ready(V),
    Eval(usize, Env),
}

#[derive(Clone)]
enum V {
    Small(i64),
    Leaf(Word),
    Crossed(Crossing, Rc<V>),
    Closure(usize, Env),
    Resume(Saved),
    Pair(Rc<(V, V)>),
    Record(usize, Rc<(V, V)>),
    Empty,
    Variant(usize, Rc<V>),
}

// A defunctionalized return block and its live arguments. The current
// evidence directory is an input to execution, never part of a closure.
#[derive(Clone)]
enum Frame {
    Join(usize, Env),
    Finish(Finish, V),
    Scalar(execute::Return, execute::Scalar),
    Registers(Rc<execute::Registers>),
    Restore(Saved),
    Mask(usize),
    Activation(usize),
    Crossing(Crossing),
    Handler {
        #[cfg(test)]
        installation: usize,
        slot: usize,
        ret: usize,
        arm: usize,
        env: Env,
    },
}

enum Stop {
    Stuck,
    Fuel,
    Request(Key, V, Weights, Saved),
}

#[derive(Default, Debug)]
struct Stats {
    #[cfg(test)]
    installations: usize,
    #[cfg(test)]
    chosen: Vec<(usize, usize, usize)>,
    direct: usize,
    joins: usize,
    slots: usize,
    probes: usize,
    jumps: usize,
    registrations: usize,
    activations: usize,
    crossings: usize,
    elided: usize,
    selected: usize, // pure selections on the CPS path
    effectful: usize,
    effect_sends: usize,
    register_reads: usize,
    register_writes: usize,
    shared_tails: usize,
    captures: usize,
    resumes: usize,
    restored: usize,  // logical frames
    copied: usize,    // frames cloned upon invocation
    spans: usize,     // read-only spans installed
    reads: usize,     // frames cloned on demand
    recut: usize,     // borrowed frames in a new capture before compaction
    compacted: usize, // frames copied to release excess backing storage
}

#[cfg(feature = "cps-experiment")]
pub(crate) use source::evaluate;
