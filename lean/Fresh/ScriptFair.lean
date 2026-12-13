import Fresh.ScriptTail
import Fresh.LogicFair

/-! Independent delayed streams. The left and right parameters refer to
    thunks. After observing the left head, rotate the right stream and
    the saved remainder into the two argument slots. -/
namespace Fresh.ScriptFair
open ScriptHandler ScriptTail Effect.Logic

variable {α : Type}

def observe (l r k : Nat) (slots : Cells (Stream α)) : Nat → Option α
  | 0 => (slots l 0).or (slots r 0)
  | i+1 => if (slots l 0).isSome then
      let staged := fun j => if j = k then tail (slots l) else slots j
      observe l r k (transfer staged [(l,r),(r,k)]) i
    else slots r (i+1)

theorem exact (l r k : Nat) (distinct : l ≠ r) (fresh : r ≠ k)
    (slots : Cells (Stream α)) (i : Nat) :
    observe l r k slots i = interleave (slots l) (slots r) i := by
  induction i generalizing slots with
  | zero => rfl
  | succ i ih =>
    rw [observe,interleave]
    split
    · let staged := fun j => if j = k then tail (slots l) else slots j
      obtain ⟨a,b⟩ := rotate staged l r k distinct
      rw [ih,a,b]
      simp [staged,fresh]
    · rfl

theorem fair (l r k : Nat) (distinct : l ≠ r) (fresh : r ≠ k)
    (slots : Cells (Stream α)) (i : Nat) (x : α) :
    (Found (slots l) i x → ∃ j, j ≤ 2*i ∧ Found (observe l r k slots) j x) ∧
    (Found (slots r) i x → ∃ j, j ≤ 2*i+1 ∧ Found (observe l r k slots) j x) := by
  rw [show observe l r k slots = interleave (slots l) (slots r) from
      funext (exact l r k distinct fresh slots)]
  exact ⟨fun h => left h _,fun h => right h _⟩

/-- A suspended copy of a body can itself be inside a later invocation
    of that same code. Resume the outer copy first, then the inner one.
    Neither restoration erases writes to shared cells. -/
def restore (privateCell : Nat → Bool) (frozen live : Cells α) : Cells α :=
  fun i => if privateCell i then frozen i else live i

theorem overlap (outer inner : Nat → Bool) (a b live : Cells α) (i : Nat) :
    let both := restore inner b (restore outer a live)
    (inner i = true → both i = b i) ∧
    (inner i = false → outer i = true → both i = a i) ∧
    (inner i = false → outer i = false → both i = live i) := by
  exact ⟨fun h => by simp [restore,h],fun h g => by simp [restore,h,g],
    fun h g => by simp [restore,h,g]⟩

theorem same_code (owns : Nat → Bool) (outer inner live : Cells α)
    (run : Cells α → Cells α) :
    let after := run (restore owns inner live)
    let returned := restore owns outer after
    (∀ i, owns i = true → returned i = outer i) ∧
      (∀ i, owns i = false → returned i = after i) := by
  exact ⟨fun i h => by simp [restore,h],fun i h => by simp [restore,h]⟩

end Fresh.ScriptFair
