import Yulang.Binary64Instructions

/-!
# Independent observations of compiled integer and rational conversions

Every observation includes the exact inputs, before scaling, and the
physical 64 bits returned by the compiled crate. Neither a native float
nor a second rounded representation participates in the check.
-/
namespace Yulang.Binary64Bands.Plan

structure Observation where
  negative : Bool
  numerator : Nat
  denominator : Nat
  word : Nat

def Observation.check (o : Observation) :=
  decide (0 < o.denominator ∧ o.word = compute o.negative o.numerator o.denominator)

def Observation.Correct (o : Observation) : Prop :=
  ∃ hd : 0 < o.denominator, o.word =
    (Binary64.toWord
      (Fresh.Number.binary64 o.negative (units o.numerator) o.denominator hd)).val

theorem Observation.check_iff (o : Observation) : o.check = true ↔ o.Correct := by
  rw [check,decide_eq_true_eq]
  constructor
  · rintro ⟨h,r⟩
    exact ⟨h,r.trans (faithful _ _ _ h)⟩
  · rintro ⟨h,r⟩
    exact ⟨h,r.trans (faithful _ _ _ h).symm⟩

theorem observations (xs : List Observation) :
    xs.all Observation.check = true ↔ ∀ o ∈ xs, o.Correct := by
  simp only [List.all_eq_true,Observation.check_iff]

theorem rejects {o : Observation} (ok : o.check)
    {w : Nat} (h : w ≠ o.word) : ({o with word := w} : Observation).check = false := by
  simp [Observation.check] at ok ⊢
  exact fun _ e => h (e.trans ok.2.symm)

end Yulang.Binary64Bands.Plan
