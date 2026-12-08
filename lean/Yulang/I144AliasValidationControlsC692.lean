import Yulang.I144AliasValidationC692

namespace Yulang.I144.C692.Finite.AliasGate.Controls
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)
open C692.ValidationControls (atBool atInt boolSample intSample)
open AliasControls (effectfulInput effectfulTwice effectfulTwiceBody effectfulBody effectfulPicks effectful_twice_actual)
open Yulang.I143.C689
open BaseUnionCode (mask)

def plan : AliasEntry.Plan effectfulInput.table effectfulInput.ast := .lambda effectfulTwiceBody effectfulBody

def picks : Choice plan :=
  (effectSample (mask [.unit]) 99,
    ⟨effectfulPicks intSample.computation boolSample.computation,
      ((intSample.immediate,boolSample.immediate),())⟩)

theorem positive_checked :
    (chosen (s := 1) atBool effectfulInput plan picks).label = "witness checked" := rfl

theorem wrong_center_unsuitable :
    (chosen (s := 1) atInt effectfulInput plan picks).label = "witness unsuitable" := rfl

theorem actual_without_choices_pending :
    (evaluate effectfulInput atBool (fun _ => none) (AliasEntry.candidate effectfulTwice)).label = "model pending" := by
  rw [effectful_twice_actual]
  rfl

theorem checked_readback :
    ∃ c, (chosen (s := 1) atBool effectfulInput plan picks).value = some c ∧
      Typed effectfulTwice (valuation atBool) c :=
  ⟨_,rfl,checked_source effectfulInput atBool (chosen atBool effectfulInput plan picks) _ rfl⟩

open AliasControls (nestedPlan)
open EscapeControls (twoLetsInput twoLets)

def captureAttempt (s : Sample) : Choice nestedPlan := (s,⟨(),()⟩)

theorem nested_at_bool_checked :
    (chosen (s := 1) atBool twoLetsInput nestedPlan (captureAttempt boolSample)).label = "witness checked" := rfl

theorem nested_int_capture_unsuitable_at_same_bool :
    (chosen (s := 1) atBool twoLetsInput nestedPlan (captureAttempt intSample)).label = "witness unsuitable" := rfl

theorem unsuitable_does_not_empty_same_world :
    (chosen (s := 1) atBool twoLetsInput nestedPlan (captureAttempt intSample)).label = "witness unsuitable" ∧
      ∃ c, Typed twoLets (valuation atBool) c :=
  ⟨nested_int_capture_unsuitable_at_same_bool,⟨_,
    checked_source twoLetsInput atBool (chosen atBool twoLetsInput nestedPlan (captureAttempt boolSample)) _ rfl⟩⟩

end Yulang.I144.C692.Finite.AliasGate.Controls
