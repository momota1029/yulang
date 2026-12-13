import Fresh.LogicFair

/-! The outer search need not have a final answer. Assume each row
    yields at least one answer. Observing index k then needs only the
    first k+1 rows, regardless of their lengths. -/
namespace Fresh.ScriptBind
open Effect.Logic

variable {α : Type}

theorem agree {l r a b : Stream α} (k : Nat)
    (hl : ∀ i, i ≤ k → l i = a i) (hr : ∀ i, i ≤ k → r i = b i) :
    interleave l r k = interleave a b k := by
  induction k generalizing l r a b with
  | zero => rw [interleave,interleave,hl 0 (by omega),hr 0 (by omega)]
  | succ k ih =>
    rw [interleave,interleave,hl 0 (by omega)]
    split
    · exact ih (fun i h => hr i (by omega)) (fun i h => hl (i+1) (by omega))
    · exact hr _ (by omega)

def Productive (rows : Nat → Stream α) := ∀ i, (rows i 0).isSome = true

theorem stable {rows : Nat → Stream α} (prod : Productive rows) (k d e : Nat)
    (leftDepth : k < d) (rightDepth : k < e) : bindRows rows d k = bindRows rows e k := by
  induction k using Nat.strongRecOn generalizing rows d e with
  | ind k ih =>
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ leftDepth)
    | succ d =>
      cases e with
      | zero => exact False.elim (Nat.not_lt_zero _ rightDepth)
      | succ e =>
        rw [bindRows,bindRows]
        cases k with
        | zero =>
          cases h : rows 0 0 with
          | some => simp [interleave,h]
          | none => have := prod 0; simp [h] at this
        | succ k =>
          rw [interleave,interleave,ite_eq_left (prod 0),ite_eq_left (prod 0)]
          exact agree k (fun i h => ih i (by omega) (fun j => prod (j+1)) d e
            (by omega) (by omega)) (fun _ _ => rfl)

def infinite (rows : Nat → Stream α) (k : Nat) := bindRows rows (k+1) k

theorem unfold {rows : Nat → Stream α} (prod : Productive rows) :
    infinite rows = interleave (rows 0) (infinite (tail rows)) := by
  funext k
  rw [infinite,stable prod k (k+1) (k+2) (by omega) (by omega),bindRows]
  exact agree k (fun _ _ => rfl) (fun i h => stable (rows := tail rows)
    (fun j => prod (j+1)) i (k+1) (i+1) (by omega) (by omega))

theorem fair {rows : Nat → Stream α} (prod : Productive rows) {i j x}
    (ans : Found (rows i) j x) :
    ∃ k, k+1 ≤ 2^i * (2*j+1) ∧ Found (infinite rows) k x := by
  let d := i + 2^i * (2*j+1) + 1
  obtain ⟨k,le,h⟩ := diagonal ans d (by unfold d; omega)
  have eq : ∀ m, m ≤ k → infinite rows m = bindRows rows d m := by
    intro m bound
    exact stable prod m _ d (by omega) (by unfold d; omega)
  refine ⟨k, le, (eq k (by omega)).trans h.1, ?_⟩
  intro m lt
  rw [eq m (by omega)]
  exact h.2 m lt

end Fresh.ScriptBind
