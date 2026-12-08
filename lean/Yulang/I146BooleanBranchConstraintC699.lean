import Yulang.I146PositivePairProbeC699

/-! Next-step source lemma for the first unselected archived branch.
No driver is changed: a generic walk may move the Boolean demand
from equality testing into its lexical value-constraint ledger. -/
namespace Yulang.I146.C699.Local.ClosedHigher.BooleanProbe

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open Yulang.I145.C697.Emitter.Data (branch_minimum)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Yulang.I145.C697.Clamp (upper_left upper_right)

def boolClamp (x : Computation) : Computation :=
  (.inter x.1 (.base .bool),x.2)

theorem clamp_boolean (x : Computation) : Common.Subtype (boolClamp x).1 (.base .bool) := upper_right _ _

theorem clamp_boolean_below (x : Computation) : Comp.le Common.model (boolClamp x) x :=
  ⟨upper_left _ _,Common.rowLe_refl _⟩

theorem admitted_boolean_below_clamp (x : Computation) (seen : Common.Subtype x.1 (.base .bool)) :
    Comp.le Common.model x (boolClamp x) :=
  ⟨(inter_upper_iff _ _ _).mpr ⟨Common.subtype_refl _,seen⟩,Common.rowLe_refl _⟩

theorem symbolic_branch_all_outcomes {S : List SemanticSignature} {Γ : List (Binding s)}
    {condition left right : Expr s} {g a b : Computation}
    (minG : Minimum S Γ condition g) (minL : Minimum S Γ left a) (minR : Minimum S Γ right b)
    (out : Computation) :
    Typing S Γ (.branch condition left right) out ↔
      Common.Subtype g.1 (.base .bool) ∧
      Comp.le Common.model (.union a.1 b.1,Common.rowJoin g.2 (Common.rowJoin a.2 b.2)) out := by
  constructor
  · intro h
    have needs : Common.Subtype g.1 (.base .bool) := by
      cases h with
      | branch test _ _ _ => exact ((minG _).mp test).1
    exact ⟨needs,(branch_minimum S Γ _ _ _ _ _ _ minG needs minL minR _).mp h⟩
  · rintro ⟨needs,h⟩
    exact (branch_minimum S Γ _ _ _ _ _ _ minG needs minL minR _).mpr h

theorem demanded_boolean_can_move_to_lexical_environment
    (body : Computation → Prop)
    (invariant : ∀ x y, Comp.le Common.model x y → Comp.le Common.model y x → body x → body y) :
    (∃ x, Common.Subtype x.1 (.base .bool) ∧ body x) ↔ ∃ x, body (boolClamp x) := by
  constructor
  · rintro ⟨x,g,h⟩
    exact ⟨x,invariant _ _ (admitted_boolean_below_clamp x g) (clamp_boolean_below x) h⟩
  · rintro ⟨x,h⟩
    exact ⟨boolClamp x,clamp_boolean x,h⟩

end Yulang.I146.C699.Local.ClosedHigher.BooleanProbe
