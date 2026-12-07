import Yulang.I143SymbolicSignatureTree689
import Audit.I143C689PlanPrincipal

namespace Yulang.I143.C689.SignatureTreeAudit
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I143.C689.SymbolicAudit (A B)
open StructuredAudit (pairVal aliasVal)
open SymbolicSignatureTree
open SymbolicFamilyRows (Occ instantiate)

def issued : Occ 2 := ⟨A,[0]⟩

theorem remains_when_structural_values_separate :
    (RowPlan.remaining A B).holds (FamilyBundleGround.valuation pairVal)
      (instantiate (FamilyBundleGround.valuation pairVal) issued) := by
  apply (signed_projection_exact _ _ (StructuredKeys.faithful pairVal) _ issued).mpr
  change C680.FreeAxisFamily.row (FamilyBundleGround.key pairVal A) (FamilyBundleGround.key pairVal A,[0]) ∧
    ¬ CommonSignedRows.Capturable [FamilyBundleGround.key pairVal B] (FamilyBundleGround.key pairVal A,[0])
  refine ⟨(row_exact _ _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro h
  have capture := List.mem_singleton.mp h.1
  exact StructuredAudit.pair_order_observable capture

theorem removed_when_structural_values_alias :
    ¬ (RowPlan.remaining A B).holds (FamilyBundleGround.valuation aliasVal)
      (instantiate (FamilyBundleGround.valuation aliasVal) issued) := by
  intro h
  have hnum := (signed_projection_exact _ _ (StructuredKeys.faithful aliasVal) _ issued).mp h
  apply hnum.2
  exact ⟨List.mem_singleton.mpr rfl,by intro i hi; exact List.mem_singleton.mp hi⟩

theorem resumed_occurrence_still_present :
    (RowPlan.emits A).holds (FamilyBundleGround.valuation aliasVal)
      (instantiate (FamilyBundleGround.valuation aliasVal) issued) := by
  apply (emits_match _ _ (StructuredKeys.faithful aliasVal) _ issued).mpr
  exact (row_exact _ _ _).mpr ⟨rfl,rfl⟩

end Yulang.I143.C689.SignatureTreeAudit
#print axioms Yulang.I143.C689.SymbolicSignatureTree.row_exact
#print axioms Yulang.I143.C689.SymbolicSignatureTree.emits_match
#print axioms Yulang.I143.C689.SymbolicSignatureTree.signed_projection_exact
#print axioms Yulang.I143.C689.SymbolicSignatureTree.numeric_agrees
#print axioms Yulang.I143.C689.SymbolicSignatureTree.returned_signature_exact
#print axioms Yulang.I143.C689.SignatureTreeAudit.remains_when_structural_values_separate
#print axioms Yulang.I143.C689.SignatureTreeAudit.removed_when_structural_values_alias
#print axioms Yulang.I143.C689.SignatureTreeAudit.resumed_occurrence_still_present
