import Std

/-! Finite counting identities for empirical classifier evaluation.
    These statements do not presuppose a probability model for the data. -/
namespace Yulang.Statistics.Classification

-- A threshold test cannot select only part of a tied score block.
theorem tie {T : Type} [LE T] [DecidableLE T] (t s : T) (labels : List L) :
    ((labels.map fun l => (s,l)).filter fun p => decide (t ≤ p.1)) =
      if t ≤ s then labels.map fun l => (s,l) else [] := by
  induction labels with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    split <;> simp_all

-- A hit or miss contributes exactly once for each case in the
-- selected block. This applies equally to thresholding and to voting.
theorem partition (positive : L → Bool) (labels : List L) :
    (labels.filter positive).length + (labels.filter fun l => !(positive l)).length =
      labels.length := by
  induction labels with
  | nil => rfl
  | cons l ls ih =>
    cases h : positive l <;> simp [h] <;> omega

-- Encoding classes injectively leaves the diagonal and every labelled
-- confusion matrix entry unchanged, including levels with no predictions.
def cell [DecidableEq L] (i j : L) (pairs : List (L × L)) :=
  (pairs.filter (fun p => decide (p.1 = i ∧ p.2 = j))).length

theorem relabel [DecidableEq L] [DecidableEq C] (code : L → C)
    (faithful : Function.Injective code) (i j : L) (pairs : List (L × L)) :
    cell (code i) (code j) (pairs.map (fun p => (code p.1,code p.2))) = cell i j pairs := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [cell, List.map_cons, List.filter_cons, faithful.eq_iff] at *
    split <;> simp only [List.length_cons, ih]

-- The impurity contribution for one class under squared-error scoring.
theorem brier {K : Type} [Lean.Grind.CommRing K] (p : K) (hit : Bool) :
    let y : K := if hit then 1 else 0
    (p-y)*(p-y) = p*p + (if hit then 1 - 2*p else 0) := by
  cases hit <;> simp <;> grind

end Yulang.Statistics.Classification
