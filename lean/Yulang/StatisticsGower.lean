import Std

/-! Masks and exact arithmetic behind Gower dissimilarities.  For an
    off-diagonal pair only positive, shared terms enter the two sums.
    The conventional zero diagonal is independent of these sums. -/
namespace Yulang.Statistics.Gower

def available (px py positive asymmetric x y : Bool) :=
  px && py && positive && (!asymmetric || x || y)

theorem symmetric (px py p a x y : Bool) :
    available px py p a x y = available py px p a y x := by
  simp [available, Bool.and_comm, Bool.or_comm, Bool.or_left_comm]

theorem masked (px py p a x y : Bool) (h : px = false ∨ py = false ∨ p = false) :
    available px py p a x y = false := by
  rcases h with h | h | h <;> simp [available, h]

theorem joint_absence (a : Bool) :
    available true true true a false false = !a := by
  simp [available]

-- On a common integer grid, averaging entries in [0,scale] with
-- nonnegative weights stays in [0,scale].  The same denominator is
-- available if and only if at least one weight is positive.
def sums : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (w, d) :: xs => (w*d + (sums xs).1, w + (sums xs).2)

theorem bounded (scale : Nat) (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, p.2 ≤ scale) : (sums xs).1 ≤ (sums xs).2 * scale := by
  induction xs with
  | nil => simp [sums]
  | cons p xs ih =>
    cases p with
    | mk w d =>
      simp only [sums, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left w (h (w, d) (by simp)))
        (ih (fun q hq => h q (by simp [hq])))

theorem comparable (xs : List (Nat × Nat)) :
    0 < (sums xs).2 ↔ ∃ p ∈ xs, 0 < p.1 := by
  induction xs with
  | nil => simp [sums]
  | cons p xs ih =>
    cases p
    simp [sums, Nat.add_pos_iff_pos_or_pos, ih]

variable {K : Type} [Lean.Grind.CommRing K]

theorem change_units (x y lo hi a b d : K) (ratio : (hi-lo)*d = x-y) :
    ((a*hi+b)-(a*lo+b))*d = (a*x+b)-(a*y+b) := by grind

theorem rescale (v w d a : K) (mean : w*d = v) : (a*w)*d = a*v := by grind

theorem append (v w d x t u : K) (mean : w*d = v)
    (update : (w+t)*u = w*d + t*x) : (w+t)*u = v + t*x := by grind

end Yulang.Statistics.Gower
