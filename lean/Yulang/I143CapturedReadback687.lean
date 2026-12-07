import Yulang.I143NegativeDecoder687

/-! Direct checked readback for the captured-let source. The certificate
only checks the grammar of actual normalized clauses; it does not
evaluate the potentially expensive returned solver list. -/
namespace Yulang.I143.C687.CapturedReadback
open CapturedBoth (input witnessed)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Declarative infer)

theorem admissible : input.Admissible := ⟨rfl,by decide⟩

theorem sub_result (a b : Computation) (p : Declarative input a)
    (le : Comp.le Common.model a b) : Declarative input b := by
  change Typing CapturedBoth.signatures ([] : List (Binding 1)) CapturedBoth.both.embed a at p
  change Typing CapturedBoth.signatures ([] : List (Binding 1)) CapturedBoth.both.embed b
  cases p with
  | lam h m => exact .lam h ⟨Common.subtype_trans m.1 le.1,Common.rowLe_trans m.2 le.2⟩

theorem exact_out (checked : DirectReceipt.checked input = true) (out : Computation) :
    Declarative input out ↔
      ∃ a ∈ (infer input).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
        Common.CompEquivalent (a.instantiate rr vv) out := by
  refine ⟨DirectReceipt.readback input admissible checked out,?_⟩
  rintro ⟨a,m,rr,vv,eq⟩
  have now := Yulang.I142.C677.resolved_recursive_core_sound142 _ input admissible a m rr vv
  exact sub_result _ _ now ⟨eq.1.1,eq.2.1⟩

theorem all_captures_returned (checked : DirectReceipt.checked input = true) (cap : Common.Row) :
    ∃ a ∈ (infer input).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      Common.CompEquivalent (a.instantiate rr vv) (witnessed cap) :=
  (exact_out checked _).mp (CapturedBoth.two_uses cap)

end Yulang.I143.C687.CapturedReadback
