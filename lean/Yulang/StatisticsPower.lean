import Std

/-! Power calculations after choosing a rejection region. -/
namespace Yulang.Statistics.Power

variable {K : Type} [Lean.Grind.CommRing K]

-- Each pair contains (weight, increment of the tail to the next term).
-- Apply from the low end for upper tails, or reverse for lower tails.
def mass : List (K × K) → K
  | [] => 0
  | (w,_) :: rest => w + mass rest

def mixture : List (K × K) → K → K
  | [], _ => 0
  | (w,d) :: rest, q => w*q + mixture rest (q+d)

def corrections : List (K × K) → K
  | [] => 0
  | (_,d) :: rest => d*mass rest + corrections rest

theorem byParts (terms : List (K × K)) (q : K) :
    mixture terms q = q*mass terms + corrections terms := by
  induction terms generalizing q with
  | nil => simp only [mixture, mass, corrections]; grind
  | cons head tail ih =>
    obtain ⟨w,d⟩ := head
    simp only [mixture, mass, corrections, ih]
    grind

theorem normalized (terms : List (K × K)) (q : K) (one : mass terms = 1) :
    mixture terms q = q + corrections terms := by
  rw [byParts, one]
  grind

-- With the two sample sizes equal the effective sample size is n/2.
theorem balanced (n effective : K) (half : 2*effective = n) :
    (n+n)*effective = n*n := by grind

-- For equal group sizes and variance in group means computed with
-- denominator k-1, the noncentrality numerator is n*(k-1)*between.
theorem anova (k n between ss : K) (variance : (k-1)*between = ss) :
    n*(k-1)*between = n*ss := by rw [← variance]; grind

-- A final adjacent bracket certifies the smallest integer meeting
-- the target under the stated monotonicity hypothesis.
theorem minimum (enough : Nat → Prop) (base n : Nat)
    (monotone : ∀ i j, base ≤ i → i ≤ j → enough i → enough j)
    (achieved : enough n) (previous : n = base ∨ ¬ enough (n-1)) :
    enough n ∧ ∀ m, base ≤ m → enough m → n ≤ m := by
  refine ⟨achieved, ?_⟩
  intro m valid hit
  rcases previous with h | h
  · omega
  · by_cases earlier : m < n
    · exact False.elim (h (monotone m (n-1) valid (by omega) hit))
    · omega

end Yulang.Statistics.Power
