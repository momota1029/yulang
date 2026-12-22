import Std

/-! Algebra for regression after choosing the design and weights.
    Exact identities only. No assumptions on a noise model or a solver's
    convergence, rank detection or rounding are inferred from the code. -/
namespace Yulang.Statistics.Regression

variable {K : Type}

-- For A = X'WX, solve R' u = c and R' z = x. A coefficient influence
-- uses u'z instead of an explicit entry of the inverse normal matrix.
theorem influence {V : Type} (dot : V → V → K) (r rt : V → V)
    (adjoint : ∀ a b, dot (rt a) b = dot a (r b))
    (c x u v z : V) (left : rt u = c) (right : rt z = x)
    (normal : rt (r v) = x) (unique : Function.Injective rt) :
    dot c v = dot u z := by
  have h : r v = z := unique (normal.trans right.symm)
  rw [← left, adjoint, h]

variable [Lean.Grind.CommRing K]

-- Applying the deleted-residual update to the fitted value.
theorem deleted (y fitted h press : K) (scaled : (1-h)*press = y-fitted) :
    y - (fitted - h*press) = press := by grind

-- A = X'X and t = X'y for the whitened design. Remove a case x,y and
-- take the step in direction u solving A u = x. The updated vector solves
-- the reduced equations. Uniqueness would require a separate rank condition.
theorem downdate {I : Type} (a : (I → K) → I → K) (predict : (I → K) → K)
    (linear : ∀ b u r i, a (fun j => b j - u j*r) i = a b i - a u i*r)
    (row : ∀ b u r, predict (fun j => b j - u j*r) = predict b - predict u*r)
    (b u x t : I → K) (y press : K) (fit : a b = t) (direction : a u = x)
    (scaled : (1-predict u)*press = y-predict b) :
    let reduced := fun j => b j - u j*press
    (∀ i, a reduced i - x i * predict reduced = t i - x i*y) ∧
      y - predict reduced = press := by
  dsimp
  rw [row]
  have h := deleted _ _ _ _ scaled
  refine ⟨?_, h⟩
  intro i
  rw [linear, fit, direction]
  calc
    _ = t i - x i*(press + (predict b - predict u*press)) := by grind
    _ = _ := by grind

-- Squared norm of the predicted change from deleting one observation.
-- The columns of the whitened design projection satisfy sum H_ji² = H_ii.
theorem cook (h e press variance p distance : K) (scaled : (1-h)*press = e)
    (defn : distance*p*variance = press*press*h) :
    distance*p*variance*(1-h)*(1-h) = e*e*h := by
  rw [defn, ← scaled]
  grind

-- A penalty row with one nonzero element increments the squared loss
-- by the corresponding coordinate's ridge penalty, leaving the intercept
-- unpenalized if no such row is added for that coordinate.
theorem augment (s q b alpha : K) (scale : q*q = alpha) :
    s + (q*b)*(q*b) = s + alpha*(b*b) := by rw [← scale]; grind

-- Change in squared residual at a coordinate update, for any row.
theorem coordinate (x e old next : K) :
    (e + x*(old-next))*(e + x*(old-next)) - e*e =
      2*e*x*(old-next) + x*x*(old-next)*(old-next) := by grind

end Yulang.Statistics.Regression
