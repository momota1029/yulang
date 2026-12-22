import Std

/-! Local operations for agglomeration and agreement of partitions.
    Heights and formulas below are interpreted in exact arithmetic. -/
namespace Yulang.Statistics.Clustering

-- Cutting a dendrogram at a later stage composes the old assignments
-- with a relabelling. Two leaves of a cluster cannot become separated.
theorem coarsen (labels : I → J) (next : J → K) (i j : I)
    (same : labels i = labels j) : (next ∘ labels) i = (next ∘ labels) j :=
  congrArg next same

-- Within-pair counts when disjoint groups of sizes a and b are joined.
-- The left side counts ordered pairs, hence twice the cross-product.
theorem pairs (a b : Nat) :
    (a+b)*(a+b-1) = a*(a-1) + b*(b-1) + 2*a*b := by
  cases a <;> cases b <;> simp <;> grind

variable {R : Type} [Lean.Grind.CommRing R]

-- For average linkage, pool the cross sums of the two old clusters.
theorem average (a b x y u v d : R) (first : a*x = u) (second : b*y = v)
    (merge : (a+b)*d = a*x+b*y) : (a+b)*d = u+v := by
  rw [merge, first, second]

-- For Ward distances, l, r, h and d are squared distances. This form
-- of the update displays its increment over the smaller input l.
theorem ward (a b c l r h d : R)
    (merge : (a+b+c)*d = (a+c)*l+(b+c)*r-c*h) :
    (a+b+c)*(d-l) = (b+c)*(r-l)+c*(l-h) := by grind

-- Equal new and old labels contribute a pair agreement, independent
-- of the names given to the classes.
theorem relabel (f : I → J) (g : I → K) (p : J → A) (q : K → B)
    (hp : Function.Injective p) (hq : Function.Injective q) (x y : I) :
    ((p (f x) = p (f y)) ↔ (q (g x) = q (g y))) ↔
    ((f x = f y) ↔ (g x = g y)) := by
  simp [hp.eq_iff, hq.eq_iff]

-- Pair totals: both, same only in the first, same only in the second,
-- and neither. Subtracting the two kinds of errors gives the Rand numerator.
theorem rand (both onlyA onlyB neither : R) :
    both + onlyA + onlyB + neither - ((both+onlyA) + (both+onlyB) - 2*both) =
    both + neither := by grind

end Yulang.Statistics.Clustering
