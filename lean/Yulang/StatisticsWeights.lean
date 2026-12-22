import Yulang.StatisticsCovariance

/-! Weighted first and second moments on a common integer grid.
Divisors stay explicit. These identities do not cover conversion or rounding. -/
namespace Yulang.Statistics.Weights
open Covariance (total)

variable {K : Type} [Lean.Grind.CommRing K]

-- The accumulated digits and the remaining fraction represent the same
-- scaled number after consuming one leading bit.
theorem digit (v m b : K) :
    2*(2*v + m) = 2*(2*v + b) + 2*(m-b) := by grind

theorem shift (x s m p t : K) (h : x = s*m) (split : t*p = s) :
    x = t*(p*m) := by grind

def pairs : List K → K
  | [] => 0
  | w :: ws => w * total ws + pairs ws

theorem offDiagonal (ws : List K) :
    2 * pairs ws = total ws * total ws - total (ws.map fun w => w*w) := by
  induction ws with
  | nil => simp [pairs, total]; grind
  | cons w ws ih =>
    simp only [pairs, total, List.map_cons]
    grind

theorem unitMass (ws : List K) (h : total ws = 1) :
    2 * pairs ws = 1 - total (ws.map fun w => w*w) := by
  rw [offDiagonal, h, Lean.Grind.Semiring.one_mul]

-- w is total weight, a and b are weighted column sums, c is the
-- weighted product sum. Translate each column by its weighted mean.
theorem centered (w a b c x y : K) (hx : w*x = a) (hy : w*y = b) :
    w*(c - x*b - y*a + w*x*y) = w*c-a*b := by
  rw [← hx, ← hy]
  grind

-- The numerator and the corrected divisor acquire the same factor.
-- The scaling factors for observations and weights may differ.
theorem grid (w a b c s u q v : K) (h : w*c-a*b = (w*w-s)*v) :
    (q*w)*(q*u*u*c) - (q*u*a)*(q*u*b) =
    ((q*w)*(q*w)-q*q*s)*u*u*v := by grind

theorem location (w a q u x : K) (h : w*x = a) :
    (q*w)*u*x = q*u*a := by grind

theorem repetition (n : Nat) (x : K) :
    total (List.replicate n x) = total (List.replicate n (1 : K)) * x := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih =>
    simp only [List.replicate_succ, total, ih]
    grind

theorem frequency (n u a b c v : K) (h : n*c-a*b = n*(n-1)*v) :
    n*(u*u*c)-(u*a)*(u*b) = n*(n-1)*u*u*v := by grind

theorem zeroMass (x y : K) : 0*x*y = 0 := by grind

-- Moving a square across a ratio permits a finite square root even
-- when the squared quantity would overflow a floating-point value.
theorem squareScale (n d a b s z : K) (ha : a*d*s*s = n*b) (hz : b*z*z = a) :
    b*(d*(s*z)*(s*z)-n) = 0 := by grind

end Yulang.Statistics.Weights
