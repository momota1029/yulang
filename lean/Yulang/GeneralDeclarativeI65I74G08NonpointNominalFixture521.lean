import Yulang.GeneralDeclarativeI65I74G08NominalCoverageMap521
import Yulang.GeneralDeclarativeWitnessReifiedViews357

set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open ResidualScope508.AuthoredJoinFixture510
open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeWitnessDeclaredState357 (observed AuthoredNominal)
open GeneralDeclarativeWitnessReifiedViews357 (modelViews models_extend)
open CommonNominalFullCarrier (subtype_refl)

def authoredOpenNativeCore521 : GeneralDeclarativeI65.State :=
  {actualJoinCore510 with current := {actualJoinCore510.current with
    ordinary := ⟨⟨[],[(22,20),(20,23),(61,10),(10,62)]⟩,[]⟩,
    visible := actualJoinCore510.current.visible ++ [observed 22 13 20 61,observed 23 13 20 62]}}

def authoredOpenNativeRequest521 : I72.Request :=
  ⟨[191,5],{actualJoinRequest510.demand with arguments := [⟨22,20,23⟩]}⟩

def authoredOpenNativeProblem521 : FullProblem :=
  liftProblem ⟨⟨authoredOpenNativeCore521,⟨fun _ _ _ _ => none⟩⟩,authoredOpenNativeRequest521⟩

def authoredOpenNativeReport521 : G08NominalReport521 :=
  {actualOriginalNominalReport521 with occurrence := authoredOpenNativeRequest521.occurrence}

theorem open_native_joins_take_the_original_named_view_without_turning_a_nonpoint_input_into_a_point521 :
    (readFiniteNominalSource521 authoredOpenNativeProblem521 authoredOpenNativeReport521 31 32 ⟨61,10,62⟩).map
      (fun j => ([j.arg.lower,j.arg.center,j.arg.upper,j.whole.lower,j.whole.center,j.whole.upper] : List Nat)) =
        some [22,20,23,61,10,62] ∧
    checkFiniteNominal521 authoredOpenNativeProblem521 authoredOpenNativeReport521 [31,32,10,10,10] = false ∧
    authoredOpenNativeCore521.current.ordinary.equations.isEmpty = true := by
  decide +kernel

theorem a_native_report_cannot_substitute_old_branch_payloads_another_request_or_an_unapproved_constructor521 :
    checkFiniteNominal521 authoredOpenNativeProblem521 authoredOpenNativeReport521 [31,32,7,10,8] = false ∧
    checkFiniteNominal521 authoredOpenNativeProblem521
      {authoredOpenNativeReport521 with centers := [(31,7),(32,8)]} [31,32,61,10,62] = false ∧
    checkFiniteNominal521 authoredOpenNativeProblem521
      {authoredOpenNativeReport521 with name := 90} [31,32,61,10,62] = false ∧
    checkFiniteNominal521 authoredOpenNativeProblem521 actualOriginalNominalReport521 [31,32,61,10,62] = false := by
  decide +kernel

def actualOpenedNativeModel521 : I72.Model :=
  let assignment := fun _ : Nat => (fixtureWholeTy517,Common.rowEmpty)
  ⟨assignment,modelViews authoredOpenNativeCore521.current assignment,fun _ => none⟩

theorem the_authored_open_native_case_has_an_actual_fitting_model521 :
    Fits authoredOpenNativeProblem521.old.state actualOpenedNativeModel521 := by
  refine ⟨models_extend (by decide +kernel) _ ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro row mem
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem
    cases mem
  · intro row mem
    exact subtype_refl _
  · intro row mem
    change row ∈ [] at mem
    cases mem
  · intro row mem
    change row ∈ [] at mem
    cases mem

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
