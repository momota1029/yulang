//! Read the actual Rust pulses. Only the instructions, actions and observations
//! cross the checker boundary. No expected result or encoded source is supplied.
use super::{data::Data, *};
use std::fmt::Write;

#[derive(Clone)]
pub(crate) enum Action {
    Answer(Word),
    Result(Word),
    Payload(Word),
    Resume(Word),
}

impl Action {
    fn input<'p>(&self) -> Feed<'p> {
        match self {
            Self::Answer(w) => Feed::Answer(Item::word(w.clone())),
            Self::Result(w) => Feed::CallResult(Job::word(w.clone())),
            Self::Payload(w) => Feed::CallPayload(Job::word(w.clone())),
            Self::Resume(w) => Feed::CallResume(Job::word(w.clone())),
        }
    }

    fn render(&self) -> String {
        let (how, w) = match self {
            Self::Answer(w) => return format!("(some (.answer (.leaf ({}))))", word(w)),
            Self::Result(w) => ("callResult", w),
            Self::Payload(w) => ("callPayload", w),
            Self::Resume(w) => ("callResume", w),
        };
        format!("(some (.{how} (.value (.leaf ({})))))", word(w))
    }
}

pub(crate) fn word(w: &Word) -> String {
    match w {
        Word::Unit => ".unit".to_owned(),
        Word::Scalar(v) => match v {
            Value::Bit(b) => format!(".bool {b}"),
            Value::Num(i) => format!(".int ({i})"),
            Value::Text(t) => {
                let scalars = t.chars().map(u32::from).collect::<Vec<_>>();
                format!(".str (String.ofList ({scalars:?}.map Char.ofNat))")
            }
            Value::Rat(r) => {
                let (n, d) = r.parts();
                format!(".rat (({n} : Rat) / {d})")
            }
            Value::Float(w) => format!(".float (Yulang.Binary64.ofWord {w})"),
        },
    }
}

pub(super) fn item(x: &Item<'_>) -> String {
    match &x.0 {
        Data::Leaf(w) => format!(".leaf ({})", word(w)),
        Data::Pair(p) => format!(".pair ({}) ({})", item(&p.0), item(&p.1)),
        Data::EmptyRecord => ".emptyRecord".to_owned(),
        Data::Record(i, p) => format!(".record {i} ({}) ({})", item(&p.0), item(&p.1)),
        Data::Variant(i, v) => format!(".variant {i} ({})", item(v)),
        Data::Closure(..) => ".closure".to_owned(),
        Data::Resume(_) => ".resume".to_owned(),
        Data::External(h) => format!(".external ({})", word(h)),
        Data::Abort => ".abort".to_owned(),
    }
}

pub(crate) fn output(h: &Pulse<'_>, dims: usize) -> String {
    match h {
        Pulse::Step(_) => ".step".to_owned(),
        Pulse::Error => ".error".to_owned(),
        Pulse::Abort(s) => format!(".abort ({})", word(&Word::Scalar(Value::Text(s.clone())))),
        Pulse::Done(v) => format!(".done ({})", item(v)),
        Pulse::Request(r) => {
            let weights = r.occurrence.weights();
            assert!(weights.keys().all(|&i| i < dims));
            let row = (0..dims)
                .map(|i| {
                    weights
                        .get(&i)
                        .map_or_else(|| "0".into(), ToString::to_string)
                })
                .collect::<Vec<_>>();
            format!(
                ".request {:?} [{}] ({})",
                r.occurrence.key,
                row.join(","),
                item(&r.payload)
            )
        }
    }
}

pub(crate) struct Trace {
    turns: Vec<String>,
    measurements: Vec<String>,
}

impl Trace {
    pub(crate) fn write(&self, buffer: &mut String, name: &str, dim: usize, vm: &str, entry: &str) {
        assert!(!self.measurements.is_empty());
        let turns = self.turns.join(",");
        let samples = self.measurements.join(",");
        writeln!(
            buffer,
            "private def turns{name} : List (Bytecode.Replay.Turn {dim} (Nat × Nat)) := [{turns}]"
        )
        .unwrap();
        writeln!(
            buffer,
            "private def log{name} : List (Bytecode.Replay.Measurement (Nat × Nat)) := [{samples}]"
        )
        .unwrap();
        writeln!(buffer,"private theorem trace{name} : Bytecode.Replay.check ({vm}) turns{name} ({entry}) log{name} := by decide +kernel").unwrap();
        writeln!(
            buffer,
            "example := Bytecode.Replay.certified _ _ _ _ trace{name}"
        )
        .unwrap();
        for mutation in ["extraRead", "wrongPulse"] {
            writeln!(
                buffer,
                "example : ¬ Bytecode.Replay.check ({vm}) turns{name} ({entry}) \
                 (Bytecode.Replay.{mutation} log{name}) := by decide +kernel"
            )
            .unwrap();
        }
    }
}

pub(crate) fn measure<'p>(
    vm: &Runtime<'p>,
    start: State<'p>,
    dims: usize,
    mut choose: impl FnMut(&Pulse<'p>) -> Option<Action>,
    extra: usize,
    limit: usize,
) -> Trace {
    let mut turns = Vec::new();
    let mut measurements = Vec::new();
    let mut s = start;
    for _ in 0..limit {
        let (h, reads) = vm.drive_counted(s, extra);
        let seen = output(&h, dims);
        let action = choose(&h);
        turns.push(format!(
            "⟨{extra},{}⟩",
            action
                .as_ref()
                .map_or_else(|| "none".to_owned(), Action::render)
        ));
        let (next, spent) = match action {
            Some(a) => vm.exchange(&h, a.input()),
            None => match h {
                Pulse::Step(s) => (Some(s), false),
                _ => (None, false),
            },
        };
        measurements.push(format!(
            "⟨⟨{seen},{}⟩,{reads},{}⟩",
            next.is_some(),
            usize::from(spent)
        ));
        match next {
            None => break,
            Some(t) => s = t,
        }
    }
    Trace {
        turns,
        measurements,
    }
}
