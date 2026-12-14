//! Compile a wrapper separately from the input computation. Reopen its
//! collector and compare the same graph and VM read on successful and
//! rejecting trees. No Rust text or executable is loaded by Lean.
use super::*;
use crate::effect::nominal::syntax::script::{Flow, RunError, Script};
use crate::recursive::branch::{Step, lists};
use std::fmt::Write;

fn image(script: &Script) -> Option<String> {
    let Flow::Control { steps, .. } = &script.flow else {
        return None;
    };
    let mut reads = steps.iter().enumerate().filter_map(|(i, step)| {
        if let Step::List(op) = step
            && let lists::Op::Read(xs, key) = op.op
        {
            Some((i, xs, key, op.to))
        } else {
            None
        }
    });
    let (i, xs, key, dest) = reads.next()?;
    if reads.next().is_some() {
        return None;
    }
    let Step::Eval(literal) = steps.get(i.checked_sub(1)?)? else {
        return None;
    };
    let value = script.code.image().index_literal(*literal)?;
    Some(format!("⟨{xs},{literal},{value},{key},{dest}⟩"))
}

pub(super) fn check(
    prelude: &Prelude,
    proof: &mut String,
    i: usize,
    source: &str,
    parent: &str,
    cases: &[(String, String)],
    inner: &str,
) {
    let open = prelude.compile_script(source.into()).unwrap();
    let [(_, list), (_, first)] = open.schemes() else {
        panic!()
    };
    assert_eq!(list.collector_report.as_deref(), Some(inner));
    assert_eq!(first.to_string(), format!("'a [{parent}, 'r] -> ['r] 'a"));
    let graph = first
        .collector_report
        .as_deref()
        .unwrap_or_else(|| panic!("{first:?}"));
    writeln!(
        proof,
        "namespace Indexed{i}
open Fresh.Effect
def wrapper : Report := {graph}
theorem checked : wrapper.checksCollector ops{i} = true := by decide +kernel
example : ({{wrapper with values := []}}).check = false := by decide +kernel
example : ({{wrapper with excluded := []}}).check = false := by decide +kernel
#print axioms checked"
    )
    .unwrap();
    for (j, (arg, _)) in cases.iter().enumerate() {
        let script = prelude
            .compile_script(format!("{source}\nfirst {arg}").into())
            .unwrap();
        assert_eq!(
            script.schemes()[1].1.collector_report.as_deref(),
            Some(graph)
        );
        let read = image(&script).expect("expected Eval of an index and a single Read");
        let answer = match script.run(&mut Vec::new(), 128) {
            Ok(roots) => {
                assert_eq!(roots.len(), 1);
                let v = roots[0].parse::<u64>().unwrap();
                format!("Fatal.value {v}")
            }
            Err(RunError::Abort(msg)) if &*msg == "index 0 out of bounds for length 0" => {
                "Fatal.stop \"bounds\"".to_owned()
            }
            other => panic!("{other:?}"),
        };
        writeln!(
            proof,
            "def read{j} : Indexed.Read := {read}
theorem valid{j} : read{j}.check = true := by decide +kernel
example : ({{read{j} with value := 1}}).check = false := by decide +kernel
example : ({{read{j} with key := read{j}.list}}).check = false := by decide +kernel
theorem exact{j} {{n : Nat}} {{α : Type}} (input target : Row n)
    (P Q : α → Prop) (dummy : α) (old : Nat → Indexed.Read.Cell α) :
    ((∀ o, wrapper.forced input o → target o) ∧ wrapper.elements P Q) ↔
      ∀ t : Trace n α, Once.Action ops{i} input P t →
        (read{j}.machine ops{i} wrapper report{i} old t).Fits target (ListFlow.normal Q) :=
  read{j}.exact ops{i} wrapper report{i} valid{j} checked checked{i} input target P Q dummy old
theorem answer{j} (old : Nat → Indexed.Read.Cell Nat) :
    read{j}.machine ops{i} wrapper report{i} old (tree{i}_{j}.action (n := 0) ops{i}) =
      {answer} := by
  rw [read{j}.agrees ops{i} wrapper report{i} valid{j},
      Indexed.result ops{i} wrapper report{i} checked checked{i}]
  rfl
#print axioms exact{j}
#print axioms answer{j}"
        )
        .unwrap();
    }
    writeln!(proof, "end Indexed{i}").unwrap();
}
