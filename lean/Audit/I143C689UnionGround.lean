import Yulang.I143UnionVocabulary689
import Audit.I143C689UnionWitness

namespace Yulang.I143.C689.UnionGroundAudit
open Yulang.I143.C687
open FamilyNormalAudit (chain table written actual_pending)
open FiniteUnionWitness (reify)
open UnionVocabulary (vocabulary)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def target := VocabularyPlan.target vocabulary (reify chain) table chain

theorem proven_admissible : target.Admissible := VocabularyPlan.admissible vocabulary _ _ _
theorem shared_ground_for_three_refs :
    GroundVocabulary.resolve (reify chain) table (FamilyNormalAudit.ref 0) =
      GroundVocabulary.resolve (reify chain) table (FamilyNormalAudit.ref 2) := rfl

theorem symbolic_and_ground_agree (out : Computation) :
    Yulang.I142.C677.Declarative target out ↔
    CommonEffectRecursiveSource.Typing
      (FamilyBundle.semantics table (GroundVocabulary.value vocabulary (reify chain))
        (GroundVocabulary.encode vocabulary (reify chain)))
      [] written.embed out :=
  VocabularyPlan.exact_commutation vocabulary (reify chain) table chain written
    (FamilyPlanEntry.infer_pending _ _ _ _ actual_pending).2.1 out

theorem grounded_with_union_is_principal (out : Computation) :
    Yulang.I142.C677.Declarative target out ↔ Comp.le Common.model
      (FamilyObligations.minimum (GroundVocabulary.value vocabulary (reify chain))
        (GroundVocabulary.encode vocabulary (reify chain)) chain) out :=
  VocabularyPlan.grounded_principal vocabulary (reify chain) table chain written
    (FamilyPlanEntry.infer_pending _ _ _ _ actual_pending).2.1 UnionWitnessAudit.reified_chain_model out

end Yulang.I143.C689.UnionGroundAudit
#print axioms Yulang.I143.C689.GroundVocabulary.exact_family_equality
#print axioms Yulang.I143.C689.GroundVocabulary.well_formed
#print axioms Yulang.I143.C689.GroundVocabulary.signature_found
#print axioms Yulang.I143.C689.VocabularyPlan.exact_commutation
#print axioms Yulang.I143.C689.VocabularyPlan.grounded_principal
#print axioms Yulang.I143.C689.VocabularyPlan.actual_checked_minimum
#print axioms Yulang.I143.C689.UnionVocabulary.union_well_kind
#print axioms Yulang.I143.C689.UnionGroundAudit.shared_ground_for_three_refs
#print axioms Yulang.I143.C689.UnionGroundAudit.symbolic_and_ground_agree
#print axioms Yulang.I143.C689.UnionGroundAudit.grounded_with_union_is_principal
