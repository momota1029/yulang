import Std

/-! Local equalities in classical and weighted principal coordinates.
    Centering formulas are doubled to avoid division assumptions. -/
namespace Yulang.Statistics.Ordination

variable {K : Type} [Lean.Grind.CommRing K]

def centered (row col grand d2 : K) := row+col-grand-d2

theorem symmetry (x y m d : K) : centered x y m d = centered y x m d := by
  unfold centered
  grind

theorem recover_distance (x y m d : K) :
    centered x x m 0 + centered y y m 0 - 2*centered x y m d = 2*d := by
  unfold centered
  grind

theorem mean_zero (x y : K) : centered x y y x = 0 := by
  unfold centered
  grind

-- The off-diagonal Lingoes update adds twice c to each squared
-- dissimilarity. For normalized weights u and v of the two points
-- and sum s of all squared normalized weights, this gives:
theorem lingoes_off (x y m d c u v s : K) :
    centered (x+2*c*(1-u)) (y+2*c*(1-v)) (m+2*c*(1-s)) (d+2*c) =
      centered x y m d + 2*c*(s-u-v) := by
  unfold centered
  grind

theorem lingoes_diagonal (x m c u s : K) :
    centered (x+2*c*(1-u)) (x+2*c*(1-u)) (m+2*c*(1-s)) 0 =
      centered x x m 0 + 2*c*(1+s-2*u) := by
  unfold centered
  grind

-- Undoing the two weight factors and the singular value scale in
-- one coordinate of a positive axis.
theorem weighted_coordinate (xi xj wi wj vi vj r : K)
    (hi : wi*xi = r*vi) (hj : wj*xj = r*vj) :
    wi*wj*(xi*xj) = r*r*(vi*vj) := by
  calc
    _ = (wi*xi)*(wj*xj) := by grind
    _ = _ := by rw [hi, hj]; grind

-- A weighted, centered direction is orthogonal to the constant
-- vector. An extra row shift therefore does not affect its score.
def pairing (xs : List (K × K)) (shift : K) :=
  (xs.map (fun p => (p.1+shift)*p.2)).sum

theorem pairing_shift (xs : List (K × K)) (t : K) :
    pairing xs t = pairing xs 0 + t*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [pairing] <;> grind
  | cons p xs ih =>
    unfold pairing at *
    simp only [List.map_cons, List.sum_cons]
    grind

theorem project_shift (xs : List (K × K)) (t : K) (h : (xs.map Prod.snd).sum = 0) :
    pairing xs t = pairing xs 0 := by rw [pairing_shift, h]; grind

-- Work with differences of squares from the smallest distance. The
-- weighted mean changes by precisely the common shift.
theorem shifted_squares (xs : List (K × K)) (d a : K)
    (h : (xs.map Prod.snd).sum = 1) :
    pairing xs (-(a*a)) - (d-a)*(d+a) = pairing xs 0 - d*d := by
  rw [pairing_shift, h]
  grind

-- S = scale*u, R = row_mean*u, G = grand_mean*u, T = mean_delta*u^3,
-- D = delta*u^2, V = axis_coefficient*u. Clearing the denominator
-- of one summand lets the implementation sum before rounding.
theorem project_numerator (u s r g t d v b : K)
    (h : 2*s*s*b = (r-g)*s*s+t-d) :
    (v*u)*((r*u-g*u)*(s*u)*(s*u)+t*u^3-u*(d*u^2)) =
      (2*(s*u)*u^3)*(s*v*b) := by
  calc
    _ = v*u^4*((r-g)*s*s+t-d) := by grind
    _ = _ := by rw [← h]; grind

theorem split_inertia (positive negative kept a b : K)
    (all : (positive+negative)*a = kept) (pos : positive*b = kept) :
    positive*(b-a) = negative*a := by grind

-- For a nonempty collection of held-out pairs, quotienting the
-- RMS values cancels the common pair count in normalized stress.
theorem validation_stress (count errors total rmse rms stress : K)
    (e : errors = count*rmse*rmse)
    (d : total = count*rms*rms)
    (s : rmse = stress*rms) :
    errors = stress*stress*total := by
  rw [e, d, s]
  grind

end Yulang.Statistics.Ordination
