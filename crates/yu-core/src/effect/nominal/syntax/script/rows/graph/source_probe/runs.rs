//! Execute the same instruction words whose cells are reported by code.rs.
//! The two sets of arguments exercise both branches and drive operations
//! with a response of the declared type.
use super::{Measurement, Value, events::Event};
use crate::effect::bytecode::{
    Job, Pulse, Runtime, Word,
    measure::{self, Action},
};
use crate::interval::{Base, Rational};

fn sample(b: Base, t: bool) -> Word {
    Word::Scalar(match b {
        Base::Bool => Value::Bit(t),
        Base::Int => Value::Num((if t { 43 } else { -31 }).into()),
        Base::Rat => Value::Rat(Rational::new(3.into(), 2.into()).unwrap()),
        Base::Str => Value::Text("風と空".into()),
        Base::Float => Value::Float(0.125f64.to_bits()),
    })
}

pub(super) fn record(i: usize, case: &Measurement, proof: &mut String) {
    let vm = Runtime::new(&[]);
    for t in [true, false] {
        let x = sample(Base::Int, t);
        let b = sample(Base::Bool, t);
        let ws = match i {
            0 | 14 => vec![b, x, sample(Base::Int, !t)],
            1 | 7 | 10 => vec![b],
            2 | 4 | 6 => vec![x],
            3 | 9 | 11 => vec![Word::Unit],
            5 => vec![b, sample(Base::Str, t)],
            8 => vec![b, sample(Base::Bool, !t)],
            12 | 13 => vec![b, sample(if t { Base::Rat } else { Base::Int }, t)],
            _ => panic!("missing arguments for report {i}"),
        };
        let words = ws.iter().map(measure::word).collect::<Vec<_>>().join(",");
        let start = vm.start(&case.program, ws.into_iter().map(Job::word).collect());
        let trace = measure::measure(
            &vm,
            start,
            0,
            |p| {
                let Pulse::Request(r) = p else { return None };
                let output = case
                    .events
                    .iter()
                    .find_map(|e| match e {
                        Event::Send(_, key, _, b) if *key == r.occurrence.key => Some(*b),
                        _ => None,
                    })
                    .unwrap();
                Some(Action::Answer(if output.unit {
                    Word::Unit
                } else {
                    sample(output.scalars.canonical().sole_atom().unwrap(), t)
                }))
            },
            if t { 0 } else { 20 },
            80,
        );
        trace.write(
            proof,
            &format!("D{i}{t}"),
            0,
            "Reading.runtime 0",
            &format!("r{i}.launch ops{i} code{i} (Reading.inputs [{words}])"),
        );
        proof.push_str(&format!(
            "example := r{i}.inspectLog ops{i} sites{i} visits{i} matched{i} (atlas{i} [] [] 0) \
             [{words}] turnsD{i}{t} logD{i}{t} traceD{i}{t} (by decide +kernel)\n"
        ));
    }
}
