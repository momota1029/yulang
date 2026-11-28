import Yulang.GeneralDeclarativeI65I74OuterMaskProfile495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty Row record mask observeTy Equivalent)
open CommonNominalFullDemand (Environment ProbeAt)
open GeneralDeclarativeRecordReconstruct330 (isField)

theorem scalar_tail_cannot_be_substituted_for_the_masked_parent495 (label : Nat) (v : Ty) :
    ¬ Equivalent (mask [label] (record label v (.base .int))) (mask [label] (.base .int)) := by
  intro wrong
  have exact := (mask_hidden_prefix_cancels_iff495 [label] label v (.base .int) (by simp)).mp wrong
  let env : Environment Row := ⟨fun _ => .top,fun _ => []⟩
  have h := exact 1 0 env (.base .int) (by simp [isField])
  change Inference.Base.int = Inference.Base.int ↔ False at h
  exact h.mp rfl

theorem bottom_tail_is_not_silently_treated_as_width495 (label : Nat) (v : Ty) :
    ¬ Equivalent (mask [label] (record label v .bottom)) (mask [label] .bottom) := by
  intro wrong
  have exact := (mask_hidden_prefix_cancels_iff495 [label] label v .bottom (by simp)).mp wrong
  let env : Environment Row := ⟨fun _ => .top,fun _ => []⟩
  have h := exact 1 0 env (.base .int) (by simp [isField])
  change True ↔ False at h
  exact h.mp trivial

#print axioms mask_hidden_prefix_cancels_iff495
#print axioms scalar_tail_cannot_be_substituted_for_the_masked_parent495
#print axioms bottom_tail_is_not_silently_treated_as_width495
end Yulang.GeneralDeclarativeI65.I72.OpenTail414
