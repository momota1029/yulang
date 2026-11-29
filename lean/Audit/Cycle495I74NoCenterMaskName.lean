import Yulang.GeneralDeclarativeI65I74NoOriginalMaskName495
import Yulang.GeneralDeclarativeI65I74MaskedWhereCenterFixture498

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open CommonNominalFullCarrier (Ty Row record mask observeTy Equivalent)
open CommonNominalFullDemand (Environment ProbeAt ProbeStep MaskedProbeStep producerLe_iff_probe)

private theorem actual_center_still_has_the_field_the_mask_removes495 :
    ¬ Equivalent (mask [20] ((unnamedCenterModel494 true).assignment 3).1)
      ((unnamedCenterModel494 true).assignment 3).1 := by
  intro wrong
  let env : Environment Row := ⟨fun _ => .top,fun _ => []⟩
  have raw : ProbeAt Common.rowLe 0 env (observeTy 1 richCenterValue494) (.field 20 .trivial) := by
    change True
    trivial
  have impossible := (producerLe_iff_probe _ _).mp (wrong.1 1) 0 env (.field 20 .trivial) raw
  change ProbeAt Common.rowLe 0 env (observeTy 1 (mask [20] richCenterValue494)) (.field 20 .trivial) at impossible
  simp [richCenterValue494,extraTail494,record,mask,observeTy,CommonNominalSyntax.Layer.evalAt,
    ProbeAt,ProbeStep,MaskedProbeStep] at impossible

theorem no_old_logical_slot_names_this_actual_unnamed_center_mask495 :
    ¬ ∃ n, oneNameAlwaysReadsCenterMask495 noCenterProblem494.state 3 20 n := by
  refine same_endpoints_with_no_named_center_residual495 3 20
    (unnamedCenterModel494 true) (unnamedCenterModel494 false)
    (same_two_authored_endpoints_can_fit_either_actual_center494 true)
    (same_two_authored_endpoints_can_fit_either_actual_center494 false)
    ?_ identical_endpoints_do_not_determine_the_center_mask494.2.2
    actual_center_still_has_the_field_the_mask_removes495
  intro n other
  simp [unnamedCenterModel494,unnamedCenterCarrier494,other]

#print axioms same_endpoints_with_no_named_center_residual495
#print axioms no_old_logical_slot_names_this_actual_unnamed_center_mask495
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
