import Std

/-! Index alignment and algebra for resampling statistics. -/
namespace Yulang.Statistics.Resampling

-- A shared vector of sampled indices preserves each original pair,
-- including multiplicity. The assertion allows non-numeric labels.
theorem aligned (x : I → X) (y : I → Y) (ids : List I) :
    (ids.map x).zip (ids.map y) = ids.map (fun i => (x i, y i)) := by
  induction ids with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem moving (n width start offset : Nat)
    (fits : start + width ≤ n) (inside : offset < width) :
    start + offset < n := by omega

theorem circular (n start offset : Nat) (nonempty : 0 < n) :
    (start + offset) % n < n := Nat.mod_lt _ nonempty

-- An exactly enumerated distribution includes the observed statistic
-- itself, once per allocation that yields it.
theorem observed (extreme : α → Bool) (x : α) (tail : List α)
    (counts : extreme x = true) :
    (List.filter extreme (x :: tail)).length = (tail.filter extreme).length + 1 := by
  simp [counts]

variable {R : Type} [Lean.Grind.CommRing R]

-- Simultaneously swapping any subset of pairs twice restores the inputs.
theorem swap (change : I → Bool) (x : I → X × X) :
    (fun i => let p := if change i then (x i).swap else x i
              if change i then p.swap else p) = x := by
  funext i
  cases change i <;> simp

theorem reflect (estimate endpoint : R) :
    estimate + (estimate - (estimate + (estimate - endpoint))) = endpoint := by grind

-- Average of jackknife pseudovalues, using the average leave-one-out
-- statistic and the original statistic.
theorem corrected (n estimate leaveMean : R) :
    n*estimate-(n-1)*leaveMean = estimate-(n-1)*(leaveMean-estimate) := by grind

-- The bias/acceleration correction to a normal quantile vanishes when
-- both corrections are zero. inv represents the reciprocal denominator.
theorem unadjusted (z z₀ a inv : R) (centered : z₀ = 0) (symmetric : a = 0)
    (inverse : inv * (1 - a*(z₀+z)) = 1) :
    z₀ + (z₀+z)*inv = z := by
  subst z₀ a
  grind

end Yulang.Statistics.Resampling
