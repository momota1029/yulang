import Yulang.GeneralDeclarativeI65I74MaskedOuterErasure495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty record mask Equivalent exactEmpty)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_trans record_congr)

def visibleNestedPayload495 : Ty := record 20 (.base .str) .emptyRecord
def repeatedOuter495 : List (Nat × Ty) :=
  [(20,.base .int),(99,visibleNestedPayload495),(20,.base .str)]

theorem two_outer_shadowed_occurrences_are_erased_but_the_nested_payload_is_not495 :
    Equivalent (mask [20] (prefixWithTail495 repeatedOuter495 .emptyRecord))
      (record 99 visibleNestedPayload495 .emptyRecord) := by
  have profile : HasWidthNonFieldProfile495 [20] .emptyRecord :=
    width_spine_has_width_profile495 [20] []
  have exact := outer_mask_filters_finite_prefix_and_preserves_masked_terminal495
    [20] repeatedOuter495 .emptyRecord profile
  have withoutExtra : Equivalent (mask [20] (.emptyRecord : Ty)) (.emptyRecord : Ty) :=
    (width_spine_mask_identity_iff495 [20] []).mpr (by simp [WidthMaskClean495])
  change Equivalent (mask [20] (prefixWithTail495 repeatedOuter495 .emptyRecord))
    (record 99 visibleNestedPayload495 (mask [20] .emptyRecord)) at exact
  exact eqv_trans exact (record_congr 99 (eqv_refl _) withoutExtra)

theorem ideal_erasure_retains_the_mask_on_the_original_exact_terminal495 :
    Equivalent (mask [20] (prefixWithTail495 repeatedOuter495 exactEmpty))
      (record 99 visibleNestedPayload495 (mask [20] exactEmpty)) := by
  exact outer_mask_filters_finite_prefix_and_preserves_masked_terminal495
    [20] repeatedOuter495 exactEmpty (exact_terminal_has_width_nonfield_profile495 [20])

theorem removing_hidden_record_names_cannot_just_restore_the_naked_exact_terminal495 :
    ¬ Equivalent (mask [20] (prefixWithTail495 repeatedOuter495 exactEmpty))
      (record 99 visibleNestedPayload495 exactEmpty) := by
  intro wrong
  have eq := ideal_erasure_retains_the_mask_on_the_original_exact_terminal495
  have compare := eqv_trans (GeneralNominalCenteredHeadMatPatternSemantics.eqv_symm eq) wrong
  let env : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have expects : CommonNominalFullDemand.ProbeAt Common.rowLe 0 env
      (CommonNominalFullCarrier.observeTy 1 (record 99 visibleNestedPayload495 exactEmpty))
      (.optional 20 (.base .int)) := by
    simp [CommonNominalFullCarrier.observeTy,record,exactEmpty,CommonNominalSyntax.Layer.evalAt,
      CommonNominalFullDemand.ProbeAt,CommonNominalFullDemand.ProbeStep,CommonNominalFullDemand.MaskedProbeStep]
  have impossible := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (compare.1 1)
    0 env (.optional 20 (.base .int)) expects
  simp [CommonNominalFullCarrier.observeTy,record,exactEmpty,mask,CommonNominalSyntax.Layer.evalAt,
    CommonNominalFullDemand.ProbeAt,CommonNominalFullDemand.ProbeStep,CommonNominalFullDemand.MaskedProbeStep] at impossible

#print axioms mask_visible_prefix_leaves_its_payload_untouched495
#print axioms width_nonfield_profile_extends_over_any_finite_prefix495
#print axioms outer_mask_filters_finite_prefix_and_preserves_masked_terminal495
#print axioms two_outer_shadowed_occurrences_are_erased_but_the_nested_payload_is_not495
#print axioms ideal_erasure_retains_the_mask_on_the_original_exact_terminal495
#print axioms removing_hidden_record_names_cannot_just_restore_the_naked_exact_terminal495
end Yulang.GeneralDeclarativeI65.I72.OpenTail414
