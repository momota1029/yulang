import Std

/-! Exact algebra used by the piecewise approximation to the normal
quantile. No analytic approximation or floating-point error bound. -/
namespace Yulang.Statistics.Quantile

variable {K : Type} [Lean.Grind.CommRing K]

-- The library stores coefficients highest degree first.
def horner (x : K) (cs : List K) (initial : K) :=
  cs.foldl (fun acc c => acc*x+c) initial

def polynomial (x : K) : List K → K
  | [] => 0
  | c :: cs => c*x^cs.length + polynomial x cs

theorem polynomialValue (x : K) (cs : List K) (initial : K) :
    horner x cs initial = initial*x^cs.length + polynomial x cs := by
  induction cs generalizing initial with
  | nil => simp [horner, polynomial]; grind
  | cons c cs ih =>
    change horner x cs (initial*x+c) = _
    rw [ih, polynomial, List.length_cons, Lean.Grind.Semiring.pow_succ]
    grind

-- The central argument only depends on the squared distance to 1/2.
def center (h p : K) (approx : K → K) :=
  (p-h) * approx (32*(p-h)^2-1)

theorem symmetry (h p : K) (half : 2*h = 1) (approx : K → K) :
    center h (1-p) approx = -center h p approx := by
  have same : 32*((1-p)-h)^2-1 = 32*(p-h)^2-1 := by grind
  unfold center
  rw [same]
  grind

-- In a tail the approximation targets the quantile times 1/t,
-- with t = sqrt(-log p). Multiplication by t restores its scale.
theorem rescale (t inv score : K) (scale : t*inv = 1) :
    t*(inv*score) = score := by grind

end Yulang.Statistics.Quantile
