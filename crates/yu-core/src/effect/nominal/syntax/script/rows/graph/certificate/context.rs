//! Check open declarations before there is a concrete invocation.
//! Compare the inferred declaration on finite traces in Lean and the VM.
use super::*;
use std::fmt::Write;
mod image;
mod project;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace ContextChecks\nopen Fresh.Effect\n");
    for (i, (arm, value, expected)) in [
        ("h (k 1 + 2)", "", 6),
        ("h (k 1 + 2) + h (k 3 + 4)", "", 40),
        ("h (k 1 * 3 + 2)", "\n    x -> x + 1", 27),
        ("h (k 1 + 2)", "\n    x -> x * 10", 60),
        ("h (k 1 + 2) + h (k 3 * 4)", "", 144),
        ("h (k 1) + h (k 3)", "\n    x -> x * 2 + 1", 36),
        ("h (k 2)", "", 4),
        ("h (k 1) + h (k 2) + h (k 3)", "\n    x -> x * x + 1", 165),
        ("h (k 1) + h (k 3)", "\n    x -> 2 * x * x + 1", 148),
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
        let (result, values) = image::run(report, 2);
        let (program, steps, ..) = image::compile(report, 2);
        let block = project::read(&program, &steps, &[report.target]);
        assert_eq!(result, expected, "{src}");
        if i == 0 {
            assert_eq!(image::run(report, 0), (0, vec![0]));
        }
        if i == 4 {
            // Reversing the two mixed paths preserves the sum.
            assert_eq!(values, [6, 24, 18, 96]);
        }
        writeln!(proof, "def c{i} : Context.Source.Report := {report}
theorem checked{i} : c{i}.check = true := by decide +kernel
def machine{i} : Context.Code.Image := {block}
theorem linked{i} : machine{i}.check c{i} = true := by decide +kernel
theorem emitted{i} {{n : Nat}} (s : Context.Code.Saved) (t : Trace n Nat) :
    Context.Windows.run (machine{i}.decl s) c{i}.rows t = Context.interpret c{i}.decl c{i}.rows t :=
  machine{i}.correspondence c{i} linked{i} s t
#print axioms emitted{i}
example : ({{ c{i} with allowed := [] }}).check = false := by decide +kernel
example : ({{ c{i} with rows := {{ c{i}.rows with excluded := [] }} }}).check = false := by decide +kernel
theorem tight{i} {{n : Nat}} (q r : Row n) :
    Context.Covers c{i}.decl c{i}.rows q r ↔ ∀ o, c{i}.rows.forced c{i}.rows.result q o → r o :=
  c{i}.principal checked{i} q r
theorem result{i} :
    Context.interpret (n := 0) c{i}.decl c{i}.rows
      (Context.Source.Report.action (key c{i}.target) 2) = .ret {result} :=
  c{i}.link 2 {result} (by rfl)
theorem stacked{i} {{n : Nat}} (q r : Row n) :
    (∀ t, StateRows.safe q t → StateRows.safe r (Context.Windows.run c{i}.decl c{i}.rows t)) ↔
      ∀ o, c{i}.rows.forced c{i}.rows.result q o → r o :=
  Context.Windows.principal c{i} checked{i} q r
theorem observed{i} : Context.Windows.run (n := 0) c{i}.decl c{i}.rows
    (Context.Windows.loop (key c{i}.target) 2 0) = .ret {result} := by
  rw [Context.Windows.link, result{i}]
#print axioms ContextChecks.observed{i}
#print axioms ContextChecks.stacked{i}
#print axioms ContextChecks.tight{i}
#print axioms ContextChecks.result{i}").unwrap();
        {
            let closed = prelude
                .compile_script(format!("{src}\nh (ask::get()+ask::get())").into())
                .unwrap();
            assert_eq!(
                closed.run(&mut Vec::new(), 32).unwrap(),
                [expected.to_string()]
            );
            let applied = closed.schemes()[0].1.context_report.as_ref().unwrap();
            assert_eq!(applied.to_string(), report.to_string());
            let (actual, argument) = project::script(&closed, &applied.keys);
            writeln!(proof,"def ordinary{i} : Context.Code.Image := {actual}
def arg{i} : List Context.Code.Step := {argument}
theorem valid{i} : ordinary{i}.check c{i} = true := by decide +kernel
theorem argument{i} {{n : Nat}} (cells : Context.Code.Cells Nat) :
    Context.Code.action (n := n) ordinary{i}.value.raw arg{i} cells =
      Context.Code.project (Context.Source.Report.action (key c{i}.target) 2) := by rfl
theorem executed{i} (s : Context.Code.Saved) (cells : Context.Code.Cells Nat) (fallback : Nat) :
    Context.Windows.run (n := 0) (ordinary{i}.decl s) c{i}.rows
      ((Context.Code.action ordinary{i}.value.raw arg{i} cells).bind fun x => .ret (x.getD fallback)) =
        .ret {result} :=
  (ordinary{i}.program c{i} valid{i} s arg{i} cells _ (argument{i} cells) fallback).trans result{i}
theorem least{i} {{n : Nat}} (s : Context.Code.Saved) (q r : Row n) :
    (∀ t, StateRows.safe q t → StateRows.safe r (Context.Windows.run (ordinary{i}.decl s) c{i}.rows t)) ↔
      ∀ o, c{i}.rows.forced c{i}.rows.result q o → r o :=
  ordinary{i}.principal c{i} valid{i} s q r
theorem counted{i} (live : Context.Code.Counted.Live) (cells : Context.Code.Cells Nat)
    (fallback : Nat) :
    Context.Code.Counted.run (n := 0) ordinary{i} live c{i}.rows
      ((Context.Code.action ordinary{i}.value.raw arg{i} cells).bind fun x => .ret (x.getD fallback)) =
        .ret {result} :=
  (Context.Code.Counted.program _ _ live valid{i} arg{i} cells _ (argument{i} cells) fallback).trans result{i}
theorem countedLeast{i} {{n : Nat}} (live : Context.Code.Counted.Live) (q r : Row n) :
    (∀ t, StateRows.safe q t → StateRows.safe r (Context.Code.Counted.run ordinary{i} live c{i}.rows t)) ↔
      ∀ o, c{i}.rows.forced c{i}.rows.result q o → r o :=
  Context.Code.Counted.principal _ _ live valid{i} q r
#print axioms counted{i}
#print axioms countedLeast{i}
#print axioms least{i}
#print axioms executed{i}").unwrap();
        }
    }
    proof.push_str("end ContextChecks\n");
}
