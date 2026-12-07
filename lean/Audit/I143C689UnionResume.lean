import Yulang.I143UnionPlanResume689
import Audit.I143C689Strip

namespace Yulang.I143.C689.UnionResumeAudit
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyNormalAudit (chain table written actual_pending)
open FiniteUnionWitness (reify)
open BaseUnionCode (Mask mask)
open UnionPlanResume
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def repaired := ready table (reify chain) chain

theorem actual_union_resume :
    resume table (reify chain) (FamilyPlanEntry.infer table written) = some repaired := rfl

theorem checked_result_exact :
    repaired.core.Admissible ∧ ∀ out : Computation,
      Yulang.I142.C677.Declarative repaired.core out ↔ Comp.le Common.model repaired.minimal out :=
  returns_principal (reify chain) table written chain actual_pending repaired actual_union_resume

theorem still_typed_without_legacy_candidates :
    Yulang.I142.C677.Declarative UnionGroundAudit.target repaired.minimal :=
  (checked_result_exact.2 _).mpr (C679.LetEta.comp_refl _)

def old_rejects : Bool :=
  match Yulang.I142.C677.infer UnionGroundAudit.target with
  | .rejected => true
  | _ => false

#guard old_rejects
#guard (resume table (reify chain) (FamilyPlanEntry.infer table written)).isSome
#guard !(resume table (fun _ => mask [.bool]) (FamilyPlanEntry.infer table written)).isSome
#guard !(resume table (fun _ => mask [.int]) (FamilyPlanEntry.infer table written)).isSome

end Yulang.I143.C689.UnionResumeAudit
#print axioms Yulang.I143.C689.UnionPlanResume.leaf_exact
#print axioms Yulang.I143.C689.UnionPlanResume.check_exact
#print axioms Yulang.I143.C689.UnionPlanResume.checked_output
#print axioms Yulang.I143.C689.UnionPlanResume.returns_principal
#print axioms Yulang.I143.C689.UnionResumeAudit.actual_union_resume
#print axioms Yulang.I143.C689.UnionResumeAudit.checked_result_exact
#print axioms Yulang.I143.C689.UnionResumeAudit.still_typed_without_legacy_candidates
