import Yulang.I143FamilyBundleGround689
import Audit.I143C689FamilyBundle
import Audit.I143C689StructuredGround

namespace Yulang.I143.C689.BundleGroundAudit
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyBundleAudit (table expected expression original_two_families_return)
open StructuredAudit (pairVal aliasVal)
open FamilyBundleGround
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def grounded := actualInput pairVal table expected
def aliasGround := actualInput aliasVal table expected

theorem split_positions :
    StructuredTable.resolve pairVal table SymbolicAudit.A ≠ StructuredTable.resolve pairVal table SymbolicAudit.B := by decide

theorem merge_positions :
    StructuredTable.resolve aliasVal table SymbolicAudit.A = StructuredTable.resolve aliasVal table SymbolicAudit.B := rfl

theorem literal_same_tree :
    grounded.body = .pair (FiniteGroundFamilies.sourceBody (StructuredTable.resolve pairVal table SymbolicAudit.A))
      (FiniteGroundFamilies.sourceBody (StructuredTable.resolve pairVal table SymbolicAudit.B)) := rfl

theorem canonical_agrees_on_all_models (c : Computation) :
    Yulang.I142.C677.Declarative grounded c ↔
      CommonEffectRecursiveSource.Typing (FamilyBundle.semantics table (valuation pairVal) (key pairVal))
        [] expression.embed c :=
  commutes pairVal table expression expected original_two_families_return c

#guard [grounded,aliasGround].all fun i =>
  let z := Yulang.I142.C677.infer i
  DirectReceipt.checked i && z.alternatives.length == 1 && !z.residual.isSome

set_option maxRecDepth 9500 in
set_option maxHeartbeats 1000000 in
set_option cbv.maxSteps 1700000 in
theorem grounded_checked : DirectReceipt.checked grounded = true := by cbv

theorem actual_holds_joint_minimum :
    PipelineImage.Image (Yulang.I142.C677.infer grounded) (principal pairVal expected) :=
  legacy_actual_if_checked pairVal table expression expected original_two_families_return grounded_checked

end Yulang.I143.C689.BundleGroundAudit

#print axioms Yulang.I143.C689.FamilyBundleGround.admissible
#print axioms Yulang.I143.C689.FamilyBundleGround.actual_lookup
#print axioms Yulang.I143.C689.FamilyBundleGround.numeric_tree_exact
#print axioms Yulang.I143.C689.FamilyBundleGround.commutes
#print axioms Yulang.I143.C689.FamilyBundleGround.legacy_actual_if_checked
#print axioms Yulang.I143.C689.BundleGroundAudit.split_positions
#print axioms Yulang.I143.C689.BundleGroundAudit.merge_positions
#print axioms Yulang.I143.C689.BundleGroundAudit.canonical_agrees_on_all_models
#print axioms Yulang.I143.C689.BundleGroundAudit.grounded_checked
#print axioms Yulang.I143.C689.BundleGroundAudit.actual_holds_joint_minimum
