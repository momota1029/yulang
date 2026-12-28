import Yulang.RegisterLoops

/-! Pairing a column with its own length. These are list observations,
    independent of the backend memory layout. -/
namespace LoopBinding
variable {α : Type}

def load (buffers : List (List α)) (id i : Nat) : Option α := do
  let xs ← buffers[id]?
  if i < xs.length then xs[i]? else none

theorem same (buffers : List (List α)) (id i : Nat) :
    load buffers id i = (buffers[id]?).bind (fun xs => xs[i]?) := by
  unfold load
  cases buffers[id]? with
  | none => rfl
  | some xs =>
    by_cases h : i < xs.length <;> simp [h]

theorem checked (buffers : List (List α)) (id i : Nat) (x : α)
    (hit : load buffers id i = some x) :
    ∃ xs, buffers[id]? = some xs ∧ i < xs.length ∧ xs[i]? = some x := by
  rw [same] at hit
  cases h : buffers[id]? with
  | none => simp [h] at hit
  | some xs =>
    simp [h] at hit
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hit
    exact ⟨xs, rfl, bound, hit⟩

#print axioms same
#print axioms checked
end LoopBinding
