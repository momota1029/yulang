import Yulang.RegisterCalls

/-! Rechecking the first argument at each row of a selection,
    provided every successful step preserves the representation. -/
namespace SelectedArgument
variable {α β : Type}

theorem recheck (valid : List α → Prop)
    (convert : List α → Option (List α))
    (checked : ∀ xs, valid xs → convert xs = some xs)
    (step : List α → β → Option (List α))
    (kept : ∀ xs i ys, valid xs → step xs i = some ys → valid ys)
    (rows : List β) (initial : List α) (ok : valid initial) :
    rows.foldlM (fun xs i => convert xs >>= fun ys => step ys i) initial =
    rows.foldlM step initial := by
  induction rows generalizing initial with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldlM_cons, checked _ ok]
    change (step initial i >>= _) = _
    cases h : step initial i with
    | none => rfl
    | some ys => exact ih ys (kept _ _ _ ok h)

#print axioms recheck
end SelectedArgument
