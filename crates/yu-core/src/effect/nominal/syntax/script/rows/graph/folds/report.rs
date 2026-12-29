//! Read back the method's two arrows and the changes made by one
//! invocation. Only tests collect these numeric witnesses.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

pub(super) struct Before {
    center: Option<Id>,
    lookups: usize,
    values: usize,
    rows: Vec<usize>,
}

pub(super) fn begin(g: &Graph, source: Id) -> Option<Before> {
    REPORTS.with_borrow(Option::is_some).then(|| Before {
        center: g.lists.get(&source).copied(),
        lookups: g.elements.len(),
        values: g.pending.len(),
        rows: g.rows.iter().map(|row| row.len()).collect(),
    })
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct Report {
    source: Id,
    center: Option<Id>,
    item: Id,
    ports: [Id; 8],
    read: (Id, Id),
    values: Vec<(Id, Id)>,
    rows: Vec<(Id, Id)>,
    joined: bool,
    repeated: bool,
}

impl Before {
    pub(super) fn finish(self, g: &Graph, source: Id, result: Id, item: Id) {
        let seed = g.ports[result].arrow.unwrap();
        let step = g.ports[seed.output].arrow.unwrap();
        let first = g.ports[step.input].arrow.unwrap();
        let last = g.ports[first.output].arrow.unwrap();
        let [(receiver, None, read)] = &g.elements[self.lookups..] else {
            panic!("a fold must request one item")
        };
        let mut rows = Vec::new();
        for (to, row) in g.rows.iter().enumerate() {
            let before = self.rows.get(to).copied().unwrap_or(0);
            rows.extend(row[before..].iter().map(|&from| (from, to)));
        }
        let report = Report {
            source,
            center: self.center,
            item,
            ports: [
                seed.input,
                first.input,
                last.input,
                last.output,
                step.output,
                first.latent,
                last.latent,
                step.latent,
            ],
            read: (*receiver, *read),
            values: g.pending.iter().skip(self.values).copied().collect(),
            rows,
            joined: g.covariant_joins.contains(&step.output),
            repeated: g.repeated.contains(&step.latent),
        };
        REPORTS.with_borrow_mut(|rs| rs.as_mut().unwrap().insert(report));
    }
}

impl Report {
    fn write(&self, proof: &mut String, i: usize) {
        let center = self.center.map_or("none".into(), |c| format!("some {c}"));
        let [
            seed,
            accepts,
            argument,
            returns,
            result,
            first,
            second,
            effects,
        ] = self.ports;
        writeln!(
            proof,
            "def p{i} : Ports := ⟨{}, {center}, {}, {seed}, {accepts}, {argument}, {returns}, \
              {result}, {first}, {second}, {effects}⟩
def r{i} : Report := ⟨{:?}, {:?}, {:?}, {}, {}⟩
example : check p{i} r{i} = true := by decide +kernel",
            self.source, self.item, self.read, self.values, self.rows, self.joined, self.repeated,
        )
        .unwrap();
    }
}

#[test]
fn check_fold_graphs() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|rs| *rs = Some(BTreeSet::new()));
    for code in [
        r"pub f(x:list int)(xs:list int)=xs.fold 0 (\a i -> x)",
        r"pub f(x:list int)(xs:list int)=xs.fold 0 (\a i -> if i==1: x else: a)",
        r"pub f(x:list int)(xs:list int)=xs.fold (just 0) (\a i -> just x)",
        r"pub f(x:list int)=[0,x,0].fold 0 (\a i -> i)",
        r"pub f xs z step=xs.fold z step",
        r"pub f xs v w=xs.fold w (\a i -> v)",
    ] {
        let (_, types) = lib.inspect_script(format!("{code}\n0").into()).unwrap();
        assert!(
            types.iter().any(|(name, ty)| name == "f" && ty.is_some()),
            "{code}"
        );
    }
    let reports = REPORTS.with_borrow_mut(|rs| rs.take().unwrap());
    assert!(reports.iter().any(|r| r.center.is_none()));
    let known = reports.iter().position(|r| r.center.is_some()).unwrap();
    let mut proof = String::from("import Yulang.FoldGraph\nopen Yulang.FoldGraph\n");
    for (i, r) in reports.iter().enumerate() {
        r.write(&mut proof, i);
    }
    // Lose the known element, lose the step result, reverse the
    // accumulator demand, or omit one of the effect and control facts.
    writeln!(
        proof,
        "example : check p{known} {{r{known} with values := r{known}.values.drop 1}} = false := by decide +kernel
example : check p{known} {{r{known} with values := r{known}.values.eraseIdx 2}} = false := by decide +kernel
example : check p{known} {{r{known} with values := r{known}.values.set 3 (p{known}.accepts, p{known}.result)}} = false := by decide +kernel
example : check p0 {{r0 with rows := r0.rows.drop 1}} = false := by decide +kernel
example : check p0 {{r0 with rows := r0.rows.take 1}} = false := by decide +kernel
example : check p0 {{r0 with joined := false}} = false := by decide +kernel
example : check p0 {{r0 with repeated := false}} = false := by decide +kernel",
    )
    .unwrap();
    if let Some(path) = std::env::var_os("YULANG_FOLD_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}
