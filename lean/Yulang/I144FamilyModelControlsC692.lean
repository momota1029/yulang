import Yulang.I144WitnessControlsC692

/-! The fallback reaches the previous nested-capture gap as a real,
model-equivalent residual: no statement that normalization already
certifies the whole generated formula follows from this theorem. -/
namespace Yulang.I144.C692.FamilyModelControls
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C689
open Yulang.I143.C688
open C690.ValuationObstruction (positive)

def nestedPlan : FamilyResidual.Packet EscapeControls.twoLetsInput :=
  FamilyResidual.packet EscapeControls.twoLetsInput

theorem actual_nested_residual :
    FamilyReplay.candidate EscapeControls.twoLets = .residual EscapeControls.twoLetsInput nestedPlan := rfl

theorem nested_residual_exact (v : Fin 1 → Common.Ty) (out : Computation) :
    nestedPlan.formula.Holds (FamilyResidual.assignment v out) ↔ Typed EscapeControls.twoLets v out :=
  nestedPlan.exact v out

theorem source_model_at_bool :
    ∃ out, nestedPlan.formula.Holds (FamilyResidual.assignment positive out) := by
  obtain ⟨out,typed⟩ := EscapeControls.two_lets_typed
  exact ⟨out,(nested_residual_exact positive out).mpr typed⟩

def boolVal : Fin 1 → TyTerm Empty := fun _ => .base .bool

theorem specialized_original_model (out : Computation) :
    (FamilyResidual.specialize nestedPlan boolVal).Holds (Core.PresenceGeneration.extend Empty.elim out) ↔
      Typed EscapeControls.twoLets positive out :=
  FamilyResidual.specialized_exact nestedPlan boolVal out

theorem shared_center_syntactic_identity (a b : SymbolicCenter.Ref n) (same : a.center = b.center) :
    (FamilyResidual.declaration a).output = (FamilyResidual.declaration b).output := by
  change (TyTerm.var (.inl (some a.center)) : TyTerm (FamilyResidual.Names n ⊕ Fin 0)) =
    .var (.inl (some b.center))
  rw [same]

end Yulang.I144.C692.FamilyModelControls
