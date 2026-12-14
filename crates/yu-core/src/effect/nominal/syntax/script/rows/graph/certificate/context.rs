//! Check open declarations before there is a concrete invocation.
//! Exercise the projected code on two requests in the Lean machine.
use super::*;
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace ContextChecks\nopen Fresh.Effect\n");
    for (i, (arm, value, expected)) in [
        ("h (k 1 + 2)", "", 6),
        ("h (k 1 + 2) + h (k 3 + 4)", "", 40),
        ("h (k 1 * 3 + 2)", "\n    x -> x + 1", 27),
        ("h (k 1 + 2)", "\n    x -> x * 10", 60),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act ask:
    our get: () -> int
our h (a:[ask] _)=catch a:
    ask::get(), k -> {arm}{value}"
        );
        let script = prelude
            .compile_script(src.as_str().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let (name, scheme) = &script.schemes()[0];
        assert_eq!(name, "h");
        let report = scheme
            .context_report
            .as_ref()
            .unwrap_or_else(|| panic!("{src}: {scheme:?}"));
        writeln!(proof, "def c{i} : Context.Source.Report := {report}
theorem checked{i} : c{i}.check = true := by decide +kernel
example : ({{ c{i} with allowed := [] }}).check = false := by decide +kernel
example : ({{ c{i} with rows := {{ c{i}.rows with excluded := [] }} }}).check = false := by decide +kernel
theorem tight{i} {{n : Nat}} (q r : Row n) :
    Context.Covers c{i}.decl c{i}.rows q r ↔ ∀ o, c{i}.rows.forced c{i}.rows.result q o → r o :=
  c{i}.principal checked{i} q r
theorem result{i} :
    Context.interpret (n := 0) c{i}.decl c{i}.rows
      (Context.Source.Report.action (key c{i}.target) 2) = .ret {expected} :=
  c{i}.link 2 {expected} (by rfl)
#print axioms ContextChecks.tight{i}
#print axioms ContextChecks.result{i}").unwrap();
    }
    proof.push_str("end ContextChecks\n");
}
