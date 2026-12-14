//! Compare the open row, the ordinary VM and the two-operation
//! handler model on the same declaration.
use super::*;
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        "namespace ReplyChecks\nopen Fresh.Effect CollectorCheck Fresh.ScriptHandlerState\n",
    );
    for (i, (arm, result)) in [("h (j 7)", 14), ("h (j 2) + h (j 3)", 20), ("9", 9)]
        .into_iter()
        .enumerate()
    {
        let src = format!(
            "act ask:
    our get: () -> int
    our next_value: () -> int
our h (x:[ask] _)=catch x:
    ask::get(), k -> h (k (ask::next_value()))
    ask::next_value(), j -> {arm}"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let h = &open.schemes()[0].1;
        let report = h
            .reply_report
            .as_deref()
            .unwrap_or_else(|| panic!("{arm}: {h:?}"));
        let code = prelude
            .compile_script(format!("{src}\nh (ask::get()+ask::get())").into())
            .unwrap();
        assert_eq!(code.schemes()[0].1.reply_report.as_deref(), Some(report));
        assert_eq!(
            code.run(&mut Vec::new(), 128).unwrap(),
            [result.to_string()]
        );
        writeln!(
            proof,
            "def d{i} : Reply.Source := {report}
theorem checked{i} : d{i}.check = true := by decide +kernel
example : ({{d{i} with request := d{i}.first}}).check = false := by decide +kernel
theorem linked{i} {{n : Nat}} (k : Nat → Trace n Nat) :
    run (d{i}.lower.handler n) (.ask (raw (key d{i}.first)) 0 k) (fun _ => 0) =
    Reply.enter (d{i}.lower.handler n) k (.ask (raw (key d{i}.request)) 0 .ret) (fun _ => 0) :=
  d{i}.step checked{i} k
theorem exists{i} (n : Nat) : ∃ f : Reply.Source.Evaluator n, d{i}.Equations f :=
  ⟨_, d{i}.solves checked{i}⟩
theorem least{i} {{n : Nat}} (f : Reply.Source.Evaluator (n+1)) (laws : d{i}.Equations f)
    (input output : Row n) :
    (∀ t, StateRows.safe input t → StateRows.safe output (d{i}.interpret f t)) ↔
      ∀ o, d{i}.rows.forced d{i}.rows.result input o → output o :=
  d{i}.source_principal checked{i} (by decide +kernel) f laws input output
theorem observed{i} (f : Reply.Source.Evaluator 1) (laws : d{i}.Equations f) :
    d{i}.interpret (n := 0) f (d{i}.action 2) = .ret {result} := by
  rw [(d{i}.unique checked{i} f).mp laws]
  rfl
#print axioms ReplyChecks.linked{i}
#print axioms ReplyChecks.exists{i}
#print axioms ReplyChecks.least{i}
#print axioms ReplyChecks.observed{i}"
        )
        .unwrap();
    }
    proof.push_str("end ReplyChecks\n");
}
