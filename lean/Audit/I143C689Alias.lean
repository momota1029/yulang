import Yulang.I143AliasResume689
import Audit.I143C689Shallow

namespace Yulang.I143.C689.AliasAudit
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I143.C689.SymbolicAudit (positive split expected sites A B)
open Yulang.I143.C689.GroundBridgeAudit (alias distinct grounded)
open Yulang.I143.C689.OuterAudit (actual_split_preserved actual_prevaluation)

def obligation : SymbolicResidual.Alias 2 := ⟨sites,A,B⟩
theorem parsed : SymbolicResidual.inspect split = some obligation := rfl
theorem aliases : obligation.Holds (FiniteGroundFamilies.value alias) :=
  ⟨rfl,Common.subtype_refl _,Common.subtype_refl _⟩

theorem separate : ¬ obligation.Holds (FiniteGroundFamilies.value distinct) := by
  intro equal
  have h := (FiniteGroundFamilies.code_faithful distinct A B).mpr equal
  change 284 = 286 at h
  contradiction

theorem verified_ready_back_to_infer :
    AliasResume.step (OuterSymbolic.infer (.family split)) alias =
      .closed (Yulang.I142.C677.infer grounded) :=
  AliasResume.actual_after_pending split obligation actual_split_preserved parsed alias aliases

theorem verified_blocked_unchanged :
    AliasResume.step (OuterSymbolic.infer (.family split)) distinct = .pendingFamily split :=
  AliasResume.failed_condition_preserves split obligation actual_split_preserved parsed distinct separate

theorem verified_settled_unchanged (v : Fin 2 → Yulang.Inference.Base) :
    AliasResume.step (OuterSymbolic.infer (.family positive)) v = .symbolic (OuterSymbolic.exported expected) :=
  rfl

end Yulang.I143.C689.AliasAudit

#print axioms Yulang.I143.C689.SymbolicResidual.inspect_exact
#print axioms Yulang.I143.C689.SymbolicResidual.judgement_exact
#print axioms Yulang.I143.C689.SymbolicResidual.private_models
#print axioms Yulang.I143.C689.SymbolicResidual.symmetric_models
#print axioms Yulang.I143.C689.AliasResume.residual_exact_models
#print axioms Yulang.I143.C689.AliasResume.actual_after_pending
#print axioms Yulang.I143.C689.AliasResume.failed_condition_preserves
#print axioms Yulang.I143.C689.AliasResume.resumed_reads_minimum
#print axioms Yulang.I143.C689.AliasAudit.verified_ready_back_to_infer
#print axioms Yulang.I143.C689.AliasAudit.verified_blocked_unchanged
#print axioms Yulang.I143.C689.AliasAudit.verified_settled_unchanged
