import Std

/-! Order bounds for empirical distribution diagnostics.
Probabilities are represented on a common integer scale where the
distance between successive empirical levels is `unit`. -/
namespace Yulang.Statistics.Goodness

-- The possible deviations occur on the two sides of a jump. At a
-- common location, only the outermost levels affect the maximum.
theorem jump (before middle after p d : Int) (lo : before ≤ middle)
    (hi : middle ≤ after) (up : after - p ≤ d) (down : p - before ≤ d) :
    middle - p ≤ d ∧ p - middle ≤ d := by omega

-- Testing whether both deviations are smaller than d is equivalent
-- to requiring the ordered, transformed observation to be in a band.
theorem band (i unit u d : Int) :
    ((i+1)*unit-u < d ∧ u-i*unit < d) ↔
    ((i+1)*unit-d < u ∧ u < i*unit+d) := by omega

theorem lowerLimit (i unit u d : Int)
    (plus : (i+1)*unit-u ≤ d) (minus : u-i*unit ≤ d) :
    unit ≤ 2*d := by
  have h : (i+1)*unit = i*unit + unit := by grind
  omega

-- If the count at a cut is the length of the prefix on its left,
-- the next order constraint can be imposed on that count alone.
theorem countCut (atRank : Nat → Int) (t : Int) (n c i : Nat) (hi : i < n)
    (left : ∀ j, j < n → (atRank j ≤ t ↔ j < c)) :
    (t < atRank i ↔ c ≤ i) ∧ (atRank i ≤ t ↔ i < c) := by
  have h := left i hi
  omega

-- Sum the mass dropped at each cut, without subtracting from one.
def losses (steps : List (Nat × Nat)) : Nat :=
  (steps.map Prod.snd).sum

inductive Flow : Nat → List (Nat × Nat) → Nat → Prop
  | done (n) : Flow n [] n
  | step (n kept lost rest final) (balance : n = kept + lost)
      (tail : Flow kept rest final) : Flow n ((kept,lost) :: rest) final

theorem conserve (total final : Nat) (steps : List (Nat × Nat))
    (path : Flow total steps final) : total = final + losses steps := by
  induction path with
  | done => simp [losses]
  | step n kept lost rest final balance _ ih =>
    have h : losses ((kept,lost) :: rest) = lost + losses rest := by simp [losses]
    rw [h]
    omega

variable {R : Type} [Lean.Grind.CommRing R]

-- Plotting positions for ranks i and n+1-i sum to one.
theorem reflected (i n a inv : R) (scale : (n+1-2*a)*inv = 1) :
    (i-a)*inv + (n+1-i-a)*inv = 1 := by grind

-- Squared deviation at the midpoint of each empirical jump, used
-- in the Cramér–von Mises statistic.
theorem midpoint (i u unit : R) :
    2 * (((i+1)*unit-u)^2 + (u-i*unit)^2) =
      (2*u-(2*i+1)*unit)^2 + unit^2 := by grind

end Yulang.Statistics.Goodness
