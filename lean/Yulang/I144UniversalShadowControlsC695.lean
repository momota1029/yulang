import Yulang.I144UniversalShadowC695

namespace Yulang.I144.C695.Shadow
open C690.Fragment (Program)
open C690.Interface (Residual)
open Yulang.I142.C677 (Input)

theorem kept_ground_residual_authentic (i : Input s)
    (r : Residual (Program.ground (n := n) i))
    (report : run (Program.ground (n := n) i) = .kept (.deferred r)) :
    legacy (.ground i) = .deferred r := by
  rw [run] at report
  cases e : legacy (Program.ground (n := n) i) with
  | returned p => simp [e,ground] at report
  | rejected bad => simp [e,ground] at report
  | deferred old =>
    by_cases no : (C690.Fragment.test (Program.ground (n := n) i) && Yulang.I143.C687.LiteralCallReject.check i) = true
    · simp [ground,e,no] at report
    · cases pack : C694.ArrowPilot.prepare i with
      | some p => simp [ground,e,no,pack] at report
      | none => simpa [ground,e,no,pack] using report

theorem authentic_pending_refinement (i : Input s) (r : Refined i n)
    (found : explain i = .clarified r) :
    legacy (.ground i) = .deferred r.before :=
  kept_ground_residual_authentic i r.before (pending_receipt_kept i r found)

theorem not_an_answer (i : Input s) (r : Refined i n) (found : explain i = .clarified r) :
    ((explain (n := n) i).view).remaining = some r.before ∧
      ((explain (n := n) i).view).plans = [] ∧ ((explain (n := n) i).view).rejects = false := by
  rw [found]
  exact ⟨rfl,rfl,rfl⟩

namespace Controls

def clarified (i : Input s) : Bool :=
  match explain (n := 1) i with
  | .clarified _ => true
  | _ => false

theorem nested_structurally_supported : supported NestedFinite.input = true := by
  decide +kernel

theorem actual_nested_refinable (r : Residual NestedFinite.program)
    (actual : C695.Controls.origin NestedFinite.input = some r) :
    ∃ q, explain (n := 1) NestedFinite.input = .clarified q ∧ q.before = r := by
  have no : (C690.Fragment.test NestedFinite.program &&
      Yulang.I143.C687.LiteralCallReject.check NestedFinite.input) = false := by decide
  have notPrepared : C694.ArrowPilot.prepare NestedFinite.input = none := by
    simp [C694.ArrowPilot.prepare,NestedFinite.unsupported]
  have kept := preserved_residual_from_actual NestedFinite.input r
    (C695.Controls.origin_readback _ _ actual) no notPrepared
  exact clarify_supported NestedFinite.input r kept NestedFinite.inside nested_structurally_supported

end Controls
end Yulang.I144.C695.Shadow
