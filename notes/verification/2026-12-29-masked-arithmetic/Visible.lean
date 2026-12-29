import Yulang.RegisterCalls

/-! Conditionally update an accumulator. If there was no update, the
    original word must remain unchanged, even when it was not normalized. -/
namespace MaskedResult
variable {α β : Type}

def step (f : α → β → α) (acc : α) (row : Bool × β) :=
  if row.1 then f acc row.2 else acc

theorem visible (c : α → α) (f : α → β → α)
    (delay : ∀ a b, c (f (c a) b) = c (f a b))
    (rows : List (Bool × β)) (seed : α) (changed : Bool) :
    rows.foldl (step (fun a b => c (f a b))) (if changed then c seed else seed) =
      if changed || rows.any Prod.fst then c (rows.foldl (step f) seed) else seed := by
  induction rows generalizing seed changed with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨bit, x⟩ := p
    cases bit
    · cases h : rest.any Prod.fst <;> simpa [step, h] using ih seed changed
    · cases changed <;> simpa [step, delay] using ih (f seed x) true

#print axioms visible
end MaskedResult
