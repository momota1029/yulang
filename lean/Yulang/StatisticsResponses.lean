import Std

/-! Conditions for collecting a count, its denominator and a row of
covariates. Equality of integer quotients uses integer division before
any conversion to a real-valued observation. -/
namespace Yulang.Statistics.Responses

theorem exactDivision (value scale : Int) :
    value % scale = 0 ↔ scale * (value / scale) = value := by
  have h := Int.emod_add_mul_ediv value scale
  omega

theorem negativeRejected (n : Int) (h : n < 0) : ¬ (0 ≤ n ∧ n ≤ 2^53) := by omega

theorem adjacentBoundary :
    (9007199254740992 : Int) ≤ 2^53 ∧ ¬ ((9007199254740993 : Int) ≤ 2^53) := by decide

variable {ι α β γ : Type}

theorem sharedRows (rows : List ι) (x : ι → α) (y : ι → β) (t : ι → γ) :
    (rows.map x).zip ((rows.map y).zip (rows.map t)) =
      rows.map (fun i => (x i, y i, t i)) := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem selected (rows : List ι) (count exposure predictors : ι → Bool) :
    ((rows.filter count).filter exposure).filter predictors =
      rows.filter (fun i => (count i && exposure i) && predictors i) := by
  simp [List.filter_filter, Bool.and_comm, Bool.and_left_comm]

theorem successesAndFailures (y n : Nat) (h : y ≤ n) : y + (n-y) = n := by omega

theorem exposureSum {K : Type} [Lean.Grind.CommRing K] (rate a b : K) :
    rate*(a+b) = rate*a+rate*b := by grind

end Yulang.Statistics.Responses
