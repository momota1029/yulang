import Yulang.RegisterCalls

/-! An independent operand and a precomputed bit at each step.
    The speculative arithmetic is still checked on a skipped row. -/
namespace MaskedUpdate
variable {α β : Type}

def step (op : α → β → Option α) (old : α) (row : Bool × β) : Option α := do
  let new ← op old row.2
  return if row.1 then new else old

theorem blocks (op : α → β → Option α)
    (chunks : List (List (Bool × β))) (start : α) :
    chunks.foldlM (fun acc part => part.foldlM (step op) acc) start =
    chunks.flatten.foldlM (step op) start := by
  induction chunks generalizing start with
  | nil => rfl
  | cons group rest ih =>
    simp only [List.foldlM_cons, List.flatten_cons, List.foldlM_append]
    cases h : group.foldlM (step op) start with
    | none => rfl
    | some s => exact ih s

#print axioms blocks
end MaskedUpdate
