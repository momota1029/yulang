import Yulang.I143GroundCommutation689
import Audit.I143C689Symbolic
import Audit.I143C688GroundProfile

namespace Yulang.I143.C689.GroundBridgeAudit
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I143.C689.SymbolicAudit (positive split observed_return expected A)
open GroundCommutation
open Yulang.Inference (Base)
open Yulang.I142.C677 (infer)

def alias : Fin 2 → Base := fun _ => .int
def distinct : Fin 2 → Base := fun i => if i = 0 then .int else .bool

def grounded := FiniteGroundFamilies.groundInput alias positive.table A
theorem both_agree : lower positive alias = some grounded ∧ lower split alias = some grounded :=
  ⟨rfl,rfl⟩
theorem split_differs_when_revealed : lower split distinct = none := rfl

#guard (lower positive distinct).isSome
#guard (infer grounded).alternatives.length == 1 && !(infer grounded).residual.isSome

theorem actual_legacy_contains_projection :
    PipelineImage.Image (infer grounded) (reencode expected alias) :=
  grounded_readback positive expected observed_return alias grounded both_agree.1
    [71,72] GroundProfileAudit.profile_ready (by decide)

end Yulang.I143.C689.GroundBridgeAudit

#print axioms Yulang.I143.C689.GroundCommutation.via_resolved_sites
#print axioms Yulang.I143.C689.GroundCommutation.from_return
#print axioms Yulang.I143.C689.GroundCommutation.original_reference_preserved
#print axioms Yulang.I143.C689.GroundCommutation.grounded_model_exact
#print axioms Yulang.I143.C689.GroundCommutation.grounded_readback
#print axioms Yulang.I143.C689.GroundCommutation.grounded_principal
#print axioms Yulang.I143.C689.GroundBridgeAudit.both_agree
#print axioms Yulang.I143.C689.GroundBridgeAudit.split_differs_when_revealed
#print axioms Yulang.I143.C689.GroundBridgeAudit.actual_legacy_contains_projection
