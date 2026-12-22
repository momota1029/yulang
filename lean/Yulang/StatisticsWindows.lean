import Std

/-! Fixed windows from adjacent blocks and weighted centered products. -/
namespace Yulang.Statistics.Windows

-- Position j in the first block needs its suffix and the next j items
-- only. No subtraction of outgoing values is required.
theorem split (xs : List A) (k j : Nat) (inside : j ≤ k) :
    (xs.take k).drop j ++ (xs.drop k).take j = (xs.drop j).take k := by
  have h := List.take_add (l := xs.drop j) (i := k-j) (j := j)
  rw [List.drop_drop, Nat.add_sub_of_le inside, Nat.sub_add_cancel inside] at h
  rw [List.drop_take, h]

-- Branching rule when locating a zero-based order statistic in the
-- multiset of active ranks.
theorem select (left right : List A) (rank : Nat) :
    (left ++ right)[rank]? =
    if rank < left.length then left[rank]? else right[rank-left.length]? := by
  split
  · exact List.getElem?_append_left ‹_›
  · exact List.getElem?_append_right (by omega)

variable {K : Type} [Lean.Grind.CommRing K]

theorem shiftedProduct (x y a b : K) :
    (x+a)*(y+b) = x*y + x*b + y*a + a*b := by grind

-- Centered first moments vanish in each block. The two remaining
-- translations contribute nm/(n+m) times the product of mean changes.
-- Cross-multiply by (n+m)^2, so no field or division axioms are needed.
theorem mergeCorrection (n m dx dy : K) :
    n*(m*dx)*(m*dy) + m*(n*dx)*(n*dy) = (n+m)*n*m*dx*dy := by grind

-- Let w be the sum of weights and s the sum of squared weights.
-- The correction w²-s can be updated without subtracting close values.
theorem weightedDenominator (w s q : K) :
    (q*w+1)*(q*w+1) - (q*q*s+1) = q*q*(w*w-s) + 2*q*w := by grind

-- Re-expressing the centered cross product in two scaled coordinates.
theorem scales (x y sx sy ix iy : K) (left : ix*sx = 1) (right : iy*sy = 1) :
    (x*ix)*(y*iy)*sx*sy = x*y := by
  calc
    _ = x*y*(ix*sx)*(iy*sy) := by grind
    _ = x*y := by rw [left, right]; grind

-- Keep a season vector with phase zero at the next expected observation.
-- Rotating after each chunk gives the same index as consuming the two
-- chunks together, including if the split is not at a period boundary.
theorem rotate (a b h p : Nat) :
    (a + (b+h)%p)%p = ((a+b)+h)%p := by
  rw [Nat.add_assoc, Nat.add_mod_mod]

-- For an even period, the mean of two adjacent window totals assigns
-- one half as much weight to each boundary as to an interior observation.
theorem evenTrend (first middle last : K) :
    (first+middle) + (middle+last) = first + 2*middle + last := by grind

-- Additive Holt-Winters. Write the level and season updates as
-- corrections to the prior state in terms of the one-step error.
theorem additive (a b s alpha gamma y : K) :
    let err := y - (a+b+s)
    let next := alpha*(y-s) + (1-alpha)*(a+b)
    next = (a+b) + alpha*err ∧
    gamma*(y-next) + (1-gamma)*s = s + gamma*(1-alpha)*err := by
  dsimp
  constructor <;> grind

end Yulang.Statistics.Windows
