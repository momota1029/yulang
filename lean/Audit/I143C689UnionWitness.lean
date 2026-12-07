import Yulang.I143FiniteUnionWitness689
import Audit.I143C689SignatureTree

namespace Yulang.I143.C689.UnionWitnessAudit
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyNormalAudit (chain table written actual_pending)
open FiniteUnionWitness
open BaseUnionCode (mask)
open Common (Ty Subtype)
open Core.PresenceGeneration (Comp)

theorem stable_under_order_and_duplicates :
    mask [.bool,.int,.bool] = mask [.int,.bool] := rfl
theorem reified_chain_model :
    FamilyObligations.obligations (valuation chain) chain :=
  reified_witness chain ((FamilyNormal.id_check chain).mp rfl)

theorem not_a_top_guess : ¬ Subtype .top (valuation chain 0) :=
  BaseUnionOrder.not_top [.int,.bool] .str (by decide)

theorem not_any_single_compiled_base (b : Yulang.Inference.Base) :
    ¬ Subtype (valuation chain 0) (.base b) := by
  intro contra
  have both := (BaseUnionOrder.source_union [.int,.bool] _).mp contra
  have i := (BaseOrder.base_iff .int b).mp (both .int (by decide))
  have z := (BaseOrder.base_iff .bool b).mp (both .bool (by decide))
  exact (by decide : ¬ Yulang.Inference.Base.int = .bool) (i.trans z.symm)

def key (r : SymbolicCenter.Ref 4) : Nat := (BaseUnionCode.specialise (reify chain) r).key

theorem original_chain_typed_at_reified_value :
    CommonEffectRecursiveSource.Typing (FamilyBundle.semantics table (valuation chain) key) [] written.embed
      (FamilyObligations.minimum (valuation chain) key chain) := by
  have scope := (FamilyPlanEntry.infer_pending table written written chain actual_pending).2.1
  exact (FamilyObligations.raw_typing table written chain scope _ _ _).mpr
    ⟨FamilyObligations.all_keep_conditions _ _ reified_chain_model,C679.LetEta.comp_refl _⟩

end Yulang.I143.C689.UnionWitnessAudit
#print axioms Yulang.I143.C689.BaseUnionOrder.excludes_probe
#print axioms Yulang.I143.C689.BaseUnionOrder.contains_base
#print axioms Yulang.I143.C689.BaseUnionOrder.subset_iff
#print axioms Yulang.I143.C689.BaseUnionOrder.not_top
#print axioms Yulang.I143.C689.BaseUnionCode.semantic_iff
#print axioms Yulang.I143.C689.BaseUnionCode.faithful
#print axioms Yulang.I143.C689.FiniteUnionWitness.reified_witness
#print axioms Yulang.I143.C689.FiniteUnionWitness.ground_eval
#print axioms Yulang.I143.C689.UnionWitnessAudit.not_a_top_guess
#print axioms Yulang.I143.C689.UnionWitnessAudit.not_any_single_compiled_base
#print axioms Yulang.I143.C689.UnionWitnessAudit.original_chain_typed_at_reified_value
