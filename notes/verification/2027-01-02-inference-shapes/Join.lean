import Yulang.ConstructorCycles

/-! Only the branch selecting the slot to mark and the ordered pair
of heads to compare. Both versions first link y to x. The actual
comparison, including child equations and failure, is shared. -/
namespace Yulang.UnifiedInference.ConstructorCycles

structure Action where
  mark : Option Nat
  compareHeads : Option (Nat × Nat)

def splitHeads : Option Nat → Option Nat → Action
  | none, none => ⟨none, none⟩
  | none, some j => ⟨some j, none⟩
  | some i, none => ⟨some i, none⟩
  | some i, some j => ⟨some i, some (i, j)⟩

theorem split_join (s : Slots) (x y : Nat) (ne : x ≠ y) :
    splitHeads (s x) (s y) =
      ⟨merge s x y x, (s y).bind (fun j => (s x).map (fun i => (i, j)))⟩ := by
  unfold merge
  simp only [ite_eq_right ne, ite_true]
  cases s x <;> cases s y <;> rfl

#print axioms split_join
#print axioms unique
end Yulang.UnifiedInference.ConstructorCycles
