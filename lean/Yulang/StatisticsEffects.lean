import Std

/-! Exact identities for comparing groups. No distributional assumptions
    or statements about sampling coverage are encoded in these lemmas. -/
namespace Yulang.Statistics.Effects

-- The number of emitted positions is n choose 2.
def pairs : List A → List (A × A)
  | [] => []
  | a :: xs => xs.map (fun b => (a,b)) ++ pairs xs

theorem pairCount (xs : List A) :
    2*(pairs xs).length + xs.length = xs.length*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_cons]
    rw [Nat.add_mul, Nat.mul_add xs.length, Nat.one_mul, Nat.mul_one]
    omega

theorem pairOrder (xs : List Nat) (sorted : xs.Pairwise (· < ·)) :
    ∀ p ∈ pairs xs, p.1 < p.2 := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    intro p member
    rcases List.mem_append.mp member with left | right
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp left
      exact head _ hb
    · exact ih tail _ right

variable {K : Type} [Lean.Grind.CommRing K]

-- In Mann-Whitney U a tie contributes one half. On multiplying by two,
-- the signed count in Cliff's delta is independent of the number of ties.
theorem dominance (greater equal less twiceU n : K)
    (u : twiceU = 2*greater + equal) (total : n = greater + equal + less) :
    twiceU - n = greater - less := by grind

-- Center each group at its own mean before translating to the grand mean.
theorem translated (xs : List K) (offset : K) :
    (xs.map (fun x => (x+offset)*(x+offset))).sum =
      (xs.map (fun x => x*x)).sum + 2*offset*xs.sum +
      (xs.map (fun _ => offset*offset)).sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

-- Count scale for the variance contribution to a log risk ratio.
theorem risk (k n v : K) (success : k*v*n = n-k) :
    k*(1+v*n) = n := by grind

-- Probability that an additional independent test rejects or an earlier
-- test already rejected, given the previous probability of no rejections.
theorem sidak (none p : K) :
    1 - none*(1-p) = (1-none) + none*p := by grind

end Yulang.Statistics.Effects
