import Yulang.I143SymbolicFamilyRows688
import Audit.I143C688Symbolic

namespace Yulang.I143.C688.FamilyRowsAudit
open SymbolicFamilyRows
open SymbolicAudit (first second)
open Common (Ty)

def evalAlias : Fin 2 → Ty := fun _ => .base .bool
def evalSeparate : Fin 2 → Ty := fun i => if i = first.center then .base .int else .bottom
def neutral : Occ 2 := ⟨second,[0]⟩
def protectedEdge : Occ 2 := ⟨second,[1]⟩
def only (p : Occ 2) : SourceRow 2 := fun x => x = p

theorem named_filter_leaves_alias :
    image evalAlias (namedRem first (only neutral)) (instantiate evalAlias neutral) := by
  refine ⟨neutral,⟨rfl,fun h => ?_⟩,⟨rfl,⟨Common.subtype_refl _,Common.subtype_refl _⟩,rfl⟩⟩
  exact (by decide : first ≠ second) h.1

theorem ground_filter_removes_alias :
    ¬ groundRem (instantiate evalAlias ⟨first,[]⟩) (image evalAlias (only neutral)) (instantiate evalAlias neutral) := by
  intro h
  apply h.2
  exact (handled_inst _ _ _).mpr
    ⟨SymbolicCenter.distinct_can_alias _ _ rfl,by simp [zero,neutral]⟩

theorem protected_alias_survives :
    groundRem (instantiate evalAlias ⟨first,[]⟩) (image evalAlias (only protectedEdge))
      (instantiate evalAlias protectedEdge) := by
  apply protected_survives evalAlias first (only protectedEdge) protectedEdge (by rfl)
  simp [zero,protectedEdge]

theorem no_single_numeric_code_over_two_valuations (key : SymbolicCenter.Ref 2 → Nat) :
    ¬ (codesFaithfully evalAlias key ∧ codesFaithfully evalSeparate key) := by
  rintro ⟨a,b⟩
  have same := (a first second).mpr (SymbolicCenter.distinct_can_alias first second rfl)
  have h := (b first second).mp same
  exact SymbolicCenter.int_not_bottom h.2.1

end Yulang.I143.C688.FamilyRowsAudit

#print axioms Yulang.I143.C688.SymbolicFamilyRows.handled_congr
#print axioms Yulang.I143.C688.SymbolicFamilyRows.handled_inst
#print axioms Yulang.I143.C688.SymbolicFamilyRows.residual_exact
#print axioms Yulang.I143.C688.SymbolicFamilyRows.named_valid_on_separated
#print axioms Yulang.I143.C688.SymbolicFamilyRows.protected_survives
#print axioms Yulang.I143.C688.SymbolicFamilyRows.numeric_only_after_instantiation
#print axioms Yulang.I143.C688.FamilyRowsAudit.named_filter_leaves_alias
#print axioms Yulang.I143.C688.FamilyRowsAudit.ground_filter_removes_alias
#print axioms Yulang.I143.C688.FamilyRowsAudit.protected_alias_survives
#print axioms Yulang.I143.C688.FamilyRowsAudit.no_single_numeric_code_over_two_valuations
