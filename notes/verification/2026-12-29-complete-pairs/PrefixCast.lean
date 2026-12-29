import Yulang.RegisterCalls

/-! Widening an already checked prefix can only change the new item. -/
namespace PrefixCast
variable {α : Type}

theorem checked (convert : α → Option α) (xs : List α)
    (same : ∀ x ∈ xs, convert x = some x) :
    xs.mapM convert = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, same x List.mem_cons_self,
      ih (fun y h => same y (List.mem_cons_of_mem x h))]
    rfl

theorem append (convert : α → Option α) (xs : List α) (x : α)
    (same : ∀ y ∈ xs, convert y = some y) :
    (xs ++ [x]).mapM convert = (convert x).map (fun y => xs ++ [y]) := by
  rw [List.mapM_append, checked convert xs same]
  cases h : convert x <;> simp [h]

theorem preserves (convert : α → Option α) (xs : List α) (x : α)
    (same : ∀ y ∈ xs, convert y = some y)
    (stable : ∀ y, convert x = some y → convert y = some y)
    (result : List α) (ok : (xs ++ [x]).mapM convert = some result) :
    ∀ y ∈ result, convert y = some y := by
  rw [append _ _ _ same] at ok
  cases h : convert x with
  | none => simp [h] at ok
  | some v =>
    simp [h] at ok
    subst result
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact same y hy
    · simp only [List.mem_singleton] at hy
      exact hy.symm ▸ stable v h

#print axioms checked
#print axioms append
#print axioms preserves
end PrefixCast
