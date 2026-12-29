import Yulang.RegisterCalls

/-! A reference has already been resolved against the live delimiters.
    No other effect occurs in a successful private traversal. -/
namespace FixedCell
variable {α β σ : Type}

theorem commit (read : σ → α) (write : σ → α → σ)
    (same : ∀ s, write s (read s) = s)
    (load : ∀ s x, read (write s x) = x)
    (last : ∀ s x y, write (write s x) y = write s y)
    (update : α → β → Option α) (state : σ) (rows : List β) (result : α)
    (ok : rows.foldlM update (read state) = some result) :
    rows.foldlM (fun s i => (update (read s) i).map (write s)) state =
    some (write state result) := by
  induction rows generalizing state with
  | nil =>
    change some (read state) = some result at ok
    rw [← Option.some.inj ok, same]
    rfl
  | cons i tail ih =>
    simp only [List.foldlM_cons] at ok ⊢
    cases h : update (read state) i with
    | none => simp [h] at ok
    | some x =>
      have rest : tail.foldlM update (read (write state x)) = some result := by
        rw [load]
        rw [h] at ok
        exact ok
      change tail.foldlM _ (write state x) = _
      rw [ih _ rest, last]

#print axioms commit
end FixedCell
