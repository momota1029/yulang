/-! A checked scalar body reads a left operand, a right operand, applies
    one fixed operation and returns. R can include an abort. A failed read
    or operation instead transfers to the original stack evaluator.
    The prepared form stores only locations, so literal values may change. -/
namespace BinaryRead

variable {V R : Type}

inductive Input (V : Type) where
  | cell (i : Nat)
  | literal (v : V)

def key : Input V → Option Nat
  | .cell i => some i
  | .literal _ => none

def read (cells : List (Option V)) : Input V → Option V
  | .cell i => cells[i]?.join
  | .literal v => some v

def load (cells : List (Option V)) (to : Nat) (now : Input V) : Option Nat → Option V
  | some i => (cells.take to)[i]?.join
  | none => match now with
    | .literal v => some v
    | .cell _ => none

theorem load_exact (cells : List (Option V)) (to : Nat) (old now : Input V)
    (valid : ∀ i ∈ key old, i < to) (stable : key old = key now) :
    load cells to now (key old) = read cells now := by
  rw [stable] at valid ⊢
  cases now with
  | literal _ => rfl
  | cell i =>
    have h := valid i (by simp [key])
    simp [load, read, key, h]

def applyOr (op : V → V → Option R) (fallback : R) (lhs rhs : Option V) : R :=
  (do op (← lhs) (← rhs)).getD fallback

theorem binary_exact (cells : List (Option V)) (to : Nat)
    (oldL oldR left right : Input V) (op : V → V → Option R) (fallback : R)
    (a : ∀ i ∈ key oldL, i < to) (b : ∀ i ∈ key oldR, i < to)
    (l : key oldL = key left) (r : key oldR = key right) :
    applyOr op fallback (load cells to left (key oldL)) (load cells to right (key oldR)) =
    applyOr op fallback (read cells left) (read cells right) := by
  rw [load_exact cells to oldL left a l, load_exact cells to oldR right b r]

#print axioms binary_exact

end BinaryRead
