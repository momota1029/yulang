// Compiled in a disposable copy of script::attached. A tail is an
// offset into one immutable tuple. No syntax or type graph construction.
use super::{Base, evidence};
use super::{Column, Dictionary, InputKey, Need, Output, PremiseKey, Selection, Signature};
use std::{cell::Cell, sync::Arc, time::Instant};

const ROLE: u64 = 5;
const FORMAT: usize = 42;

#[derive(Clone, Copy)]
enum Input {
    Tail(usize),
    Element(usize),
}

struct Tuple {
    end: usize,
    step: Dictionary,
    base: Dictionary,
    calls: Cell<usize>,
}

impl evidence::Inputs<Input> for Tuple {
    fn identity(&self, input: Input) -> usize {
        match input {
            Input::Tail(i) => 2 * i,
            Input::Element(i) => 2 * i + 1,
        }
    }

    fn lookup(
        &self,
        input: Input,
        role: u64,
        key: InputKey,
    ) -> Result<evidence::Found<'_, Input>, Selection> {
        assert_eq!((role, key), (ROLE, InputKey::Nominal(FORMAT)));
        self.calls.set(self.calls.get() + 1);
        Ok(evidence::Found::Rule(match input {
            Input::Tail(i) if i < self.end => &self.step,
            Input::Tail(_) | Input::Element(_) => &self.base,
        }))
    }

    fn parameter(&self, input: Input, index: usize) -> Result<Input, Selection> {
        match (input, index) {
            (Input::Tail(i), 0) => Ok(Input::Element(i)),
            (Input::Tail(i), 1) => Ok(Input::Tail(i + 1)),
            _ => unreachable!(),
        }
    }

    fn nominal(&self, _: Input) -> Option<(usize, usize)> {
        unreachable!()
    }
    fn atom(&self, _: Input) -> Result<Base, Selection> {
        unreachable!()
    }
}

pub fn measure() {
    let role = Arc::new(Signature {
        id: ROLE,
        name: "Render".into(),
        output: Some("repr".into()),
        rows: vec![],
        unary: None,
    });
    let need = |param| Need {
        param,
        role: role.clone(),
        key: PremiseKey::Nominal(FORMAT),
        upper: None,
        row_upper: vec![],
        group: 0,
        rows: vec![],
    };
    let base = Dictionary {
        output: Some(Output::Direct(Column::Fixed(Base::Str))),
        needs: Arc::from([]),
        rows: Arc::from([]),
        bodies: Default::default(),
    };
    let mut env = Tuple {
        end: 0,
        step: Dictionary {
            output: Some(Output::Child(0)),
            needs: Arc::from([need(0), need(1)]),
            ..base.clone()
        },
        base,
        calls: Cell::new(0),
    };
    println!("elements,lookups,entries,median_ns,samples_ns");
    for n in [0, 1, 1000, 10000, 50000, 100000, 200000] {
        env.end = n;
        let mut samples = vec![];
        for round in 0..8 {
            env.calls.set(0);
            let start = Instant::now();
            let mut done = evidence::Completed::new();
            let Ok(answer) = evidence::resolve_in(
                &env,
                Input::Tail(0),
                ROLE,
                InputKey::Nominal(FORMAT),
                |_| unreachable!(),
                &mut done,
            ) else {
                panic!()
            };
            let entries = done.len();
            drop(done);
            let ns = start.elapsed().as_nanos();
            assert_eq!(env.calls.get(), 2 * n + 1);
            assert_eq!(entries, if n == 0 { 0 } else { 2 * n + 1 });
            assert_eq!(answer.height, n);
            assert!(matches!(
                answer.value,
                Some(evidence::ValueOf::Fixed(Base::Str))
            ));
            if round > 0 {
                samples.push(ns);
            }
        }
        let mut sorted = samples.clone();
        sorted.sort_unstable();
        let times = samples
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(" ");
        println!(
            "{n},{},{},{},{times}",
            2 * n + 1,
            if n == 0 { 0 } else { 2 * n + 1 },
            sorted[3]
        );
    }
}
