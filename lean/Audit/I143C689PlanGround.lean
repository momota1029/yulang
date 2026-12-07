import Yulang.I143PlanGround689
import Audit.I143C689Plan

namespace Yulang.I143.C689.PlanGroundAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (split)
open PlanAudit (bVal mixed pending whole_tree_is_pending closes_all_at_bool)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)

def target := PlanGround.target bVal split.table pending
def minimum := FamilyObligations.minimum (FamilyBundleGround.valuation bVal) (FamilyBundleGround.key bVal) pending

#guard DirectReceipt.checked target
#guard (Yulang.I142.C677.infer target).alternatives.length == 1 &&
  !(Yulang.I142.C677.infer target).residual.isSome

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
set_option cbv.maxSteps 2100000 in
theorem receipt : DirectReceipt.checked target = true := by cbv

theorem actual_infer_readback :
    PipelineImage.Image (Yulang.I142.C677.infer target) minimum :=
  PlanGround.actual_ground_after_pending bVal split.table pending mixed
    whole_tree_is_pending minimum closes_all_at_bool receipt

theorem grounded_model (out : Computation) :
    Yulang.I142.C677.Declarative target out ↔ Comp.le Common.model minimum out :=
  PlanGround.exact_pending_ground bVal split.table pending mixed whole_tree_is_pending minimum closes_all_at_bool out

end Yulang.I143.C689.PlanGroundAudit
#print axioms Yulang.I143.C689.PlanGround.ground_leaf
#print axioms Yulang.I143.C689.PlanGround.canonical_model
#print axioms Yulang.I143.C689.PlanGround.exact_commutation
#print axioms Yulang.I143.C689.PlanGround.exact_pending_ground
#print axioms Yulang.I143.C689.PlanGround.actual_ground_after_pending
#print axioms Yulang.I143.C689.PlanGroundAudit.receipt
#print axioms Yulang.I143.C689.PlanGroundAudit.grounded_model
#print axioms Yulang.I143.C689.PlanGroundAudit.actual_infer_readback
