import Std

/-! Local identities for example 22, with exact arithmetic.
    No invertibility, convergence or probabilistic assertions. -/
namespace Yulang.ProfileCluster

section Projection
variable {K : Type} [Lean.Grind.CommRing K]

-- a = c'δ, b = c'v, v = I⁻¹c. The constrained component of the
-- direction δ − v (a/b) vanishes if the reciprocal exists.
theorem fixed (a b inv : K) (ok : b * inv = 1) :
    a - b * (a * inv) = 0 := by
  have h : b * (a * inv) = a * (b * inv) := by grind
  rw [h, ok]; grind

-- The numerator of a one-way cluster variance squares the *sum*
-- of the projected scores of each group, including cross terms.
theorem cross (s t : K) :
    (s + t) * (s + t) = s*s + (s*t + t*s) + t*t := by grind

end Projection

-- A single cluster's accumulated influence is independent of
-- contributions from all the other keys sharing its hash bucket.
theorem collect {Row S : Type} (accept : Row → Bool)
    (add : S → Row → S) (rows : List Row) (z : S) :
    rows.foldl (fun s r => if accept r then add s r else s) z =
      (rows.filter accept).foldl add z := by
  induction rows generalizing z with
  | nil => rfl
  | cons r rs ih => cases h : accept r <;> simp [h, ih]

end Yulang.ProfileCluster
