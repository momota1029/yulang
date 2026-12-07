import Yulang.I143StructuredProfile689
import Audit.I143C689StructuredKeys

namespace Yulang.I143.C689.StructuredGroundAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive expected A)
open OuterAudit (actual_prevaluation)
open StructuredAudit (pairVal aliasVal)
open StructuredProfile
open Core.PresenceGeneration (Comp)

def pairInput := StructuredTable.input pairVal positive.table A
def arrowInput := StructuredTable.input aliasVal positive.table A
theorem resolves_pair : project positive pairVal = some pairInput := rfl
theorem resolves_arrow : project positive aliasVal = some arrowInput := rfl

set_option maxRecDepth 7000 in
set_option maxHeartbeats 700000 in
theorem pair_check : DirectReceipt.checked (StructuredTable.singleton pairVal A) = true := by cbv

set_option maxRecDepth 7000 in
set_option maxHeartbeats 700000 in
theorem arrow_check : DirectReceipt.checked (StructuredTable.singleton aliasVal A) = true := by cbv

#guard [pairInput,arrowInput].all fun i =>
  let z := Yulang.I142.C677.infer i
  z.alternatives.length == 1 && !z.residual.isSome

theorem recovered_pair :
    ∃ w ∈ (Yulang.I142.C677.infer pairInput).alternatives, ∃ (rr : w.RParameters) (vv : w.VParameters),
      ∀ out, Yulang.I142.C677.Declarative pairInput out ↔ Comp.le Common.model (w.instantiate rr vv) out :=
  actual_has_principal_at_gate positive (OuterSymbolic.exported expected) actual_prevaluation
    pairVal pairInput resolves_pair pair_check

theorem recovered_arrow :
    ∃ w ∈ (Yulang.I142.C677.infer arrowInput).alternatives, ∃ (rr : w.RParameters) (vv : w.VParameters),
      ∀ out, Yulang.I142.C677.Declarative arrowInput out ↔ Comp.le Common.model (w.instantiate rr vv) out :=
  actual_has_principal_at_gate positive (OuterSymbolic.exported expected) actual_prevaluation
    aliasVal arrowInput resolves_arrow arrow_check

end Yulang.I143.C689.StructuredGroundAudit
#print axioms Yulang.I143.C689.StructuredProfile.complete_menu
#print axioms Yulang.I143.C689.StructuredProfile.member_checked
#print axioms Yulang.I143.C689.StructuredProfile.uses_returned_reference
#print axioms Yulang.I143.C689.StructuredProfile.actual_has_principal_at_gate
#print axioms Yulang.I143.C689.StructuredProfile.actual_has_principal
#print axioms Yulang.I143.C689.StructuredGroundAudit.pair_check
#print axioms Yulang.I143.C689.StructuredGroundAudit.arrow_check
#print axioms Yulang.I143.C689.StructuredGroundAudit.recovered_pair
#print axioms Yulang.I143.C689.StructuredGroundAudit.recovered_arrow
