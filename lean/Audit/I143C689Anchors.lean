import Yulang.I143AnchoredFamily689
import Audit.I143C689FamilyNormal

namespace Yulang.I143.C689.AnchorsAudit
open Yulang.I143.C687
open FamilyNormalAudit (chain ref)
open FamilyNormal (bound joins_exact id_check)
open AnchoredFamily
open Common (Ty)

def allTop : Fin 4 → Ty := fun _ => .top
def allInt : Fin 4 → Ty := fun _ => .base .int

theorem top_anchor_is_allowed :
    ∃ v, FamilyFrame.Extends [2] allTop v ∧ FamilyObligations.obligations v chain :=
  (feasibility chain [2] allTop).mpr
    ⟨(id_check chain).mp rfl,fun _ _ => CommonEffectTypeNormalisation.subtype_top _,
      fun _ _ _ _ _ => ⟨Common.subtype_refl _,Common.subtype_refl _⟩⟩

theorem fixed_int_anchor_blocks_bool :
    ¬ ∃ v, FamilyFrame.Extends [0] allInt v ∧ FamilyObligations.obligations v chain := by
  intro h
  have bound := ((feasibility chain [0] allInt).mp h).2.1 0 List.mem_cons_self
  have control : Common.Subtype (.base .bool) (.base .int) :=
    Common.subtype_trans ((Common.common_union_is_join _ _ _).mp
      (Common.subtype_refl (FamilyNormal.bound chain 0))).1 bound
  have no := (BaseOrder.base_iff _ _).mp control
  contradiction

def aliasOnly := FamilyObligations.Plan.leaf ⟨⟨⟨0,1⟩,ref 0,ref 1⟩,.send⟩
def splitAmbient : Fin 4 → Ty := fun i => if i = 0 then .base .bool else .base .int

theorem unlike_captures_conflict_even_without_literals :
    ¬ ∃ v, FamilyFrame.Extends [0,1] splitAmbient v ∧ FamilyObligations.obligations v aliasOnly := by
  intro h
  have equ := ((feasibility aliasOnly [0,1] splitAmbient).mp h).2.2
      0 List.mem_cons_self 1 (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have impossible := (BaseOrder.base_iff .bool .int).mp equ.1
  contradiction

end Yulang.I143.C689.AnchorsAudit
#print axioms Yulang.I143.C689.AnchoredFamily.anchor_given
#print axioms Yulang.I143.C689.AnchoredFamily.anchor_exists
#print axioms Yulang.I143.C689.AnchoredFamily.anchor_same_group
#print axioms Yulang.I143.C689.AnchoredFamily.keeps_captures
#print axioms Yulang.I143.C689.AnchoredFamily.witness_equiv_fill
#print axioms Yulang.I143.C689.AnchoredFamily.satisfies
#print axioms Yulang.I143.C689.AnchoredFamily.feasibility
#print axioms Yulang.I143.C689.AnchorsAudit.top_anchor_is_allowed
#print axioms Yulang.I143.C689.AnchorsAudit.fixed_int_anchor_blocks_bool
#print axioms Yulang.I143.C689.AnchorsAudit.unlike_captures_conflict_even_without_literals
