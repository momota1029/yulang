import Std

/-! Local identities for right-censored curves, incidence and pair counts. -/
namespace Yulang.Statistics.Survival

-- Events and censorings at a time both belong to that time's risk set.
theorem risk (n d c : Nat) (fits : d + c ≤ n) :
    n - (d + c) + d + c = n := by omega

-- Before scoring a tied time, the active set consists of later times
-- and same-time censorings. The tied event block is not yet in the set.
theorem comparable (later censored failures : Nat) :
    failures * (later+censored) = failures*later + failures*censored :=
  Nat.mul_add ..

-- The score tree counts each comparable subject once. For one failure,
-- subjects below the score, above it or tied with it exhaust the tree.
theorem updateCounts (same opposite ties total below tied : Nat)
    (fits : tied + below ≤ total) :
    let above := total - tied - below
    (same + below) + (opposite + above) + (ties + tied) =
      same + opposite + ties + total := by
  dsimp
  omega

variable {R : Type} [Lean.Grind.CommRing R]

-- Splitting a step at a censoring time leaves its integrated area unchanged.
theorem area (lo mid hi probability : R) :
    (mid-lo)*probability + (hi-mid)*probability = (hi-lo)*probability := by grind

-- Updating at a common time for two kinds of events preserves the total
-- probability assigned to survival and both cumulative incidences.
theorem incidence (s p q a b : R) :
    s*(1-(a+b)) + (p+s*a) + (q+s*b) = s+p+q := by grind

theorem conditional (t u invS invT : R) (nz : t*invT = 1) :
    (t*invS)*(u*invT) = u*invS := by
  calc
    _ = u*invS*(t*invT) := by grind
    _ = u*invS := by rw [nz]; grind

-- Greenwood variance of an integrated curve when two successive
-- intervals share the old cumulative term and only the later one
-- sees the added event. This is the suffix-area update.
theorem greenwood (a b old added : R) :
    a*a*old + 2*a*b*old + b*b*(old+added) =
    (a+b)*(a+b)*old + b*b*added := by grind

-- Reversing the risk score interchanges concordant and discordant
-- pairs and leaves score ties unchanged.
theorem ties (c d t : R) :
    (2*c+t) + (2*d+t) = 2*(c+d+t) := by grind

end Yulang.Statistics.Survival
