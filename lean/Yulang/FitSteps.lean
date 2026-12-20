import Std

/-! Local rewrites in example 22. The stage function includes rounding
    at every arithmetic operation. No associativity is assumed. -/
namespace Yulang.FitSteps

variable {A : Type}

def series (step : A → Nat → A) (seed : A) :=
  let a := step (step seed 12) 11
  let b := step (step a 10) 9
  let c := step (step b 8) 7
  let d := step (step c 6) 5
  let e := step (step d 4) 3
  step (step e 2) 1

theorem series_eq (step : A → Nat → A) (seed : A) :
    (List.range 12).foldl (fun r k => step r (12 - k)) seed = series step seed := by
  rfl

-- Model the bytes remaining after at most one leading sign. A short
-- integer probe can fail definitively, or require the original parser
-- (e.g. overflow). The probe's error classification is a premise.
def decimal (convert : List Nat → A) (digits : List Nat) : Option A :=
  if digits ≠ [] ∧ ∀ b ∈ digits, 48 ≤ b ∧ b ≤ 57 then some (convert digits) else none

theorem reject_eq (convert : List Nat → A) (digits : List Nat)
    (bad : digits = [] ∨ ∃ b ∈ digits, b < 48 ∨ 57 < b) :
    decimal convert digits = none := by
  apply ite_eq_right
  intro valid
  rcases bad with empty | ⟨b, inside, illegal⟩
  · exact valid.1 empty
  · have bounds := valid.2 b inside
    omega

section Coordinates

-- One entry for each predictor, excluding the intercept. The same
-- identity applies to a logit, a linear prediction, or a score change.
variable {R : Type} [Lean.Grind.CommRing R]

structure Term (R : Type) where
  value : R
  origin : R
  inverseScale : R
  coefficient : R

def normalized (t : Term R) :=
  (t.value - t.origin) * t.inverseScale * t.coefficient

def slope (t : Term R) := t.inverseScale * t.coefficient

def restore (a : R) (terms : List (Term R)) :=
  terms.foldl (fun b t => b - t.origin * slope t) a

theorem restore_eq (a : R) (terms : List (Term R)) :
    restore a terms + (terms.map (fun t => t.value * slope t)).sum =
      a + (terms.map normalized).sum := by
  induction terms generalizing a with
  | nil => simp [restore]
  | cons t ts ih =>
    have tail := ih (a - t.origin * slope t)
    simp only [restore, List.foldl_cons, List.map_cons, List.sum_cons] at tail ⊢
    unfold normalized slope at tail ⊢
    grind

end Coordinates
end Yulang.FitSteps
