import Yulang.I143NotJustLeastWitness689
import Audit.I143C689AnchoredInterval

namespace Yulang.I143.C689.NotLeastAudit
open Yulang.I143.C688
open FamilyNormalAudit (chain ref)
open FiniteUnionWitness (valuation)
open SymbolicFamilyRows (Ground Rel instantiate)
open Common (Ty)
open NotJustLeastWitness

def larger : Fin 4 → Ty := fun _ => .top

theorem larger_has_all_models : FamilyObligations.obligations larger chain := by
  apply (FamilyNormal.models chain larger).mpr
  exact ⟨(FamilyNormal.id_check chain).mp rfl,fun _ _ _ => ⟨Common.subtype_refl _,Common.subtype_refl _⟩,
    fun _ => CommonEffectTypeNormalisation.subtype_top _⟩

theorem both_valuations_legal :
    FamilyObligations.obligations (valuation chain) chain ∧
    FamilyObligations.obligations larger chain :=
  ⟨UnionWitnessAudit.reified_chain_model,larger_has_all_models⟩

theorem value_order_does_not_identify_atom :
    Common.Subtype (valuation chain 0) (larger 0) ∧
    ¬ Rel (instantiate (valuation chain) ⟨ref 0,[0]⟩) (instantiate larger ⟨ref 0,[0]⟩) := by
  refine ⟨CommonEffectTypeNormalisation.subtype_top _,?_⟩
  intro h
  exact UnionWitnessAudit.not_a_top_guess h.2.1.2

theorem one_fixed_atom_loses_a_legal_instance (z : Ground) :
    ¬ (Rel z (instantiate (valuation chain) ⟨ref 0,[0]⟩) ∧
       Rel z (instantiate larger ⟨ref 0,[0]⟩)) :=
  a_fixed_row_atom_cannot_replace_two_instances _ _ _ (fun h => UnionWitnessAudit.not_a_top_guess h.2) z

end Yulang.I143.C689.NotLeastAudit
#print axioms Yulang.I143.C689.NotJustLeastWitness.occurs_exactly_at_same_value
#print axioms Yulang.I143.C689.NotJustLeastWitness.cannot_share_one_ground_head
#print axioms Yulang.I143.C689.NotJustLeastWitness.a_fixed_row_atom_cannot_replace_two_instances
#print axioms Yulang.I143.C689.NotLeastAudit.both_valuations_legal
#print axioms Yulang.I143.C689.NotLeastAudit.value_order_does_not_identify_atom
#print axioms Yulang.I143.C689.NotLeastAudit.one_fixed_atom_loses_a_legal_instance
