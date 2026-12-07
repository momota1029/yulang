import Yulang.I143AnchoredInterval689

/-! A least feasible value type is not a principal invariant family
instance. Even if two legal valuations are ordered as ordinary value
types, the corresponding family-qualified occurrences need not agree. -/
namespace Yulang.I143.C689.NotJustLeastWitness
open Yulang.I143.C688
open SymbolicCenter (Ref)
open SymbolicFamilyRows (Occ Ground Rel instantiate)
open Common (Ty Equivalent)

theorem occurs_exactly_at_same_value (u v : Fin n → Ty) (r : Ref n) (w : List Int) :
    Rel (instantiate u ⟨r,w⟩) (instantiate v ⟨r,w⟩) ↔ Equivalent (u r.center) (v r.center) := by
  exact ⟨fun h => h.2.1,fun h => ⟨rfl,h,rfl⟩⟩

theorem cannot_share_one_ground_head (a b z : Ground) (disagree : ¬ Equivalent a.parameter b.parameter) :
    ¬ (Rel z a ∧ Rel z b) := by
  rintro ⟨x,y⟩
  exact disagree (Common.equivalent_trans ⟨x.2.1.2,x.2.1.1⟩ y.2.1)

theorem a_fixed_row_atom_cannot_replace_two_instances (u v : Fin n → Ty) (r : Ref n)
    (notSame : ¬ Equivalent (u r.center) (v r.center)) (z : Ground) :
    ¬ (Rel z (instantiate u ⟨r,[0]⟩) ∧ Rel z (instantiate v ⟨r,[0]⟩)) :=
  cannot_share_one_ground_head _ _ _ notSame

end Yulang.I143.C689.NotJustLeastWitness
