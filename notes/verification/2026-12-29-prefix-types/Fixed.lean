import Yulang.RegisterCalls

/-! A certificate is only carried forward for elements fixed by the
    conversion. There is deliberately no claim about other elements. -/
namespace FixedElements
variable {α : Type} {cast : α → Option α}

def Checked (cast : α → Option α) (xs : List α) : Prop :=
  ∀ x ∈ xs, cast x = some x

theorem combined {xs ys : List α} (left : Checked cast xs) (right : Checked cast ys) :
    Checked cast (xs ++ ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (left x) (right x)

theorem extend {xs : List α} {x : α} (ok : Checked cast xs) (same : cast x = some x) :
    Checked cast (xs ++ [x]) ∧ Checked cast (x :: xs) := by
  have one : Checked cast [x] := by
    intro y h
    rwa [List.mem_singleton.mp h]
  exact ⟨combined ok one, combined one ok⟩

theorem reuse (xs : List α) (ok : Checked cast xs) :
    xs.mapM cast = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, ok x List.mem_cons_self,
      ih (fun y h => ok y (List.mem_cons_of_mem x h))]
    rfl

#print axioms combined
#print axioms extend
#print axioms reuse
end FixedElements
