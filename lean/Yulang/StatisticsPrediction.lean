import Std

/-! Composition, held-out evaluation, feature substitutions and
the finite rank used for a split conformal interval. -/
namespace Yulang.Statistics.Prediction

theorem batch (preprocess : X → Z) (predict : Z → Y) (rows : List X) :
    (rows.map preprocess).map predict = rows.map (predict ∘ preprocess) := by
  simp only [List.map_map]

-- Index sets are supplied independently of the data. The predictor
-- itself (including all its preprocessing) only sees the training rows.
def fit (train : List (X × Y) → Model) (is : List I) (x : I → X) (y : I → Y) :=
  train (is.map fun i => (x i, y i))

theorem heldOut (train : List (X × Y) → Model) (is : List I)
    (x x' : I → X) (y y' : I → Y)
    (hx : ∀ i ∈ is, x i = x' i) (hy : ∀ i ∈ is, y i = y' i) :
    fit train is x y = fit train is x' y' := by
  unfold fit
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [hx i hi, hy i hi]

def replace [DecidableEq J] (j : J) (x : I → J → V) (v : I → V) :=
  fun i k => if k = j then v i else x i k

theorem changed [DecidableEq J] (j : J) (x : I → J → V) (v : I → V) (i : I) :
    replace j x v i j = v i := by simp [replace]

theorem unchanged [DecidableEq J] (j k : J) (x : I → J → V) (v : I → V)
    (other : k ≠ j) (i : I) : replace j x v i k = x i k := by
  simp [replace, other]

theorem restore [DecidableEq J] (j : J) (x : I → J → V) (perm inv : I → I)
    (inverse : Function.RightInverse inv perm) :
    let swapped := replace j x (fun i => x (perm i) j)
    replace j swapped (fun i => swapped (inv i) j) = x := by
  funext i k
  by_cases h : k = j
  · simp [replace, h, inverse i]
  · simp [replace, h]

-- The least positive k with k/(n+1) ≥ a/b, expressed without division.
theorem rank (k n a b : Nat) (hk : 0 < k)
    (above : (n+1)*a ≤ k*b) (below : (k-1)*b < (n+1)*a) :
    0 < k ∧ (n+1)*a ≤ k*b ∧ ∀ j, (n+1)*a ≤ j*b → k ≤ j := by
  refine ⟨hk, above, ?_⟩
  intro j h
  by_cases earlier : j < k
  · have le := Nat.mul_le_mul_right b (show j ≤ k-1 by omega)
    omega
  · omega

-- A bound on an absolute residual is equivalent to membership in
-- the interval around the fitted value. Endpoints count as covered.
theorem covered (y fitted r : Int) :
    (-r ≤ y - fitted ∧ y - fitted ≤ r) ↔
      (fitted - r ≤ y ∧ y ≤ fitted + r) := by omega

end Yulang.Statistics.Prediction
