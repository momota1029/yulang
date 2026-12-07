import Yulang.I143FiniteUnionReduction689
import Audit.I143C689MinimalUnionFailure

namespace Yulang.I143.C689.SourceRepairAudit
open Yulang.I143.C687
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Core.PresenceGeneration (TyTerm)

theorem literal_pure_control_recognized :
    PureBranchAdapter.normalize StripAudit.two = StripAudit.one := rfl

theorem actual_reused_entry :
    PureBranchAdapter.run StripAudit.two = C678.resume StripAudit.one := rfl

def control : Input 1 :=
  ⟨StripAudit.one.declarations,[],
   .handler .all 0 (.branch (.request 0 (.lit .unit)) StripAudit.action StripAudit.action)
     (.var 0) (.lit .bool)⟩

theorem effectful_guard_is_not_erased :
    PureBranchAdapter.normalize control = control := rfl

#guard FiniteUnionReduction.compare (.base .bool : TyTerm Empty) MinimalUnionCounterexample.argTerm == some true
#guard FiniteUnionReduction.compare MinimalUnionCounterexample.argTerm (.base .bool) == some false
#guard (FiniteUnionReduction.compare (.var 0 : TyTerm Nat) (.base .bool)).isNone

end Yulang.I143.C689.SourceRepairAudit
#print axioms Yulang.I143.C689.PureBranchAdapter.preserved
#print axioms Yulang.I143.C689.PureBranchAdapter.pending_exact
#print axioms Yulang.I143.C689.PureBranchAdapter.actual_sound
#print axioms Yulang.I143.C689.FiniteUnionReduction.reading_sound
#print axioms Yulang.I143.C689.FiniteUnionReduction.exact_comparison
#print axioms Yulang.I143.C689.FiniteUnionReduction.not_right_split
#print axioms Yulang.I143.C689.SourceRepairAudit.literal_pure_control_recognized
#print axioms Yulang.I143.C689.SourceRepairAudit.actual_reused_entry
#print axioms Yulang.I143.C689.SourceRepairAudit.effectful_guard_is_not_erased
