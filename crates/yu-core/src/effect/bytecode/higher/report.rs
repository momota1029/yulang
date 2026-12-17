//! The serializer shares the existing raw program and scalar printers.
//! Slot indices always refer to actual produced data. The opaque tags in
//! observations are never used to construct an input.
use super::*;
use std::fmt::Write;

pub(super) struct Cases {
    proof: String,
}

impl Cases {
    pub(super) fn new() -> Self {
        Self {
            proof: String::from(
                "import Yulang.WindowByteRouteTrace\n\
                 open Yulang.UnifiedInference.ArrowPackets.Windows\n\
                 open Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode\n",
            ),
        }
    }

    pub(super) fn record<'p>(
        &mut self,
        name: &str,
        library: &'p [Program],
        trial: Trial<'p>,
    ) -> Report {
        let vm = Runtime::new(library);
        let actual = trial.record(&vm);
        let out = &mut self.proof;
        let entries = join(library, encode);
        writeln!(out,"private def vm{name} : Bytecode.Runtime {DIMS} (Nat × Nat) := Replay.prepare #[{entries}]").unwrap();
        writeln!(
            out,
            "private def trial{name} : Higher.Trial {DIMS} (Nat × Nat) := ⟨[{}],{}, {:?},[{}]⟩",
            join(&trial.sources, source),
            encode(trial.program),
            trial.bindings,
            join(&trial.turns, turn)
        )
        .unwrap();
        let samples = join(&actual.providers, |(h, n)| format!("⟨{h},{n}⟩"));
        let body = match &actual.body {
            Some(items) => format!("some [{}]", join(items, observation)),
            None => "none".to_owned(),
        };
        writeln!(
            out,
            "private def log{name} : Higher.Report (Nat × Nat) := ⟨[{samples}],{body}⟩"
        )
        .unwrap();
        writeln!(out,"private theorem trace{name} : Higher.check vm{name} trial{name} log{name} := by decide +kernel").unwrap();
        writeln!(out,"example := (Higher.certified (Physical.prepare vm{name}) trial{name} log{name}).mp trace{name}").unwrap();
        // This width comes from the target that ran the trace. In particular,
        // external integer handles themselves need not fit into usize.
        writeln!(
            out,
            "example := (Physical.Calls.certified (Physical.prepare vm{name}) (2 ^ {}) (by decide +kernel) trial{name} log{name}).mp trace{name}",
            usize::BITS
        )
        .unwrap();
        writeln!(
            out,
            "example := (Physical.Routing.certified (Physical.prepare vm{name}) (2 ^ {}) (by decide +kernel) trial{name} log{name}).mp trace{name}",
            usize::BITS
        )
        .unwrap();
        for change in ["extraRead", "wrongFeed"] {
            writeln!(out,"example : ¬ Higher.check vm{name} trial{name} (Higher.{change} log{name}) := by decide +kernel").unwrap();
        }
        actual
    }

    // The producer tags and costs agree. Only the later application
    // distinguishes the captured environment, saved windows or signed debt.
    pub(super) fn distinguish(&mut self, name: &str, other: &str) {
        writeln!(
            self.proof,
            "example : log{name}.providers = log{other}.providers := by decide +kernel"
        )
        .unwrap();
        writeln!(
            self.proof,
            "example : ¬ Higher.check vm{name} trial{name} log{other} := by decide +kernel"
        )
        .unwrap();
    }

    pub(super) fn finish(self) {
        if let Some(path) = std::env::var_os("YULANG_HIGHER_REPORT") {
            std::fs::write(path, self.proof).unwrap();
        }
    }
}

fn join<T>(items: &[T], f: impl Fn(&T) -> String) -> String {
    items.iter().map(f).collect::<Vec<_>>().join(",")
}

fn source(src: &Source<'_>) -> String {
    match src {
        Source::Word(v) => format!(".word ({})", measure::word(v)),
        Source::External(v) => format!(".external ({})", measure::word(v)),
        Source::Abort => ".abort".to_owned(),
        Source::Delay(p, args) => format!(".delay ({}) {args:?}", encode(p)),
        Source::Result(p, args, m) => format!(".obtain .result ({}) {args:?} {m}", encode(p)),
        Source::Payload(p, args, m) => format!(".obtain .payload ({}) {args:?} {m}", encode(p)),
    }
}

fn turn((extra, act): &Turn) -> String {
    let cmd = match act {
        None => "none".to_owned(),
        Some(Input::Answer(i)) => format!("some (.answer {i})"),
        Some(Input::Result(i)) => format!("some (.callResult {i})"),
        Some(Input::Payload(i)) => format!("some (.callPayload {i})"),
        Some(Input::Resume(i)) => format!("some (.callResume {i})"),
    };
    format!("({extra},{cmd})")
}

fn observation(m: &Observation) -> String {
    format!(
        "⟨⟨{},{}⟩,{},{}⟩",
        m.output,
        m.continues,
        m.fetches,
        usize::from(m.exchange)
    )
}
