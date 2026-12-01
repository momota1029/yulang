import Yulang.GeneralDeclarativeI65I74G08ThreePlainFixture517
import Yulang.GeneralDeclarativeI65I74G08WholeCaptureScope517

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (value)
open CommonNominalFullCarrier (Equivalent)

def actualLocalWholeReport517 : LocalPlainWholeReport517 :=
  ⟨fixtureTag517,0,0,[701],genuineWholeWords517⟩

def localWholePhysicalWitness517 : LocalPlainWholeWitness517 := ⟨0,0,1,2,3⟩

theorem a_real_report_passes_and_cannot_swap_the_issuer_or_binder_order517 :
    checkLocalPlainWholeReport517 mergeFixtureState517 mergeFixtureRequest517
      actualLocalWholeReport517 localWholePhysicalWitness517 = true ∧
    checkLocalPlainWholeReport517 mergeFixtureState517 mergeFixtureRequest517
      {actualLocalWholeReport517 with issuer := [700]} localWholePhysicalWitness517 = false ∧
    checkLocalPlainWholeReport517 mergeFixtureState517 mergeFixtureRequest517
      {actualLocalWholeReport517 with copies := genuineWholeWords517.reverse} localWholePhysicalWitness517 = false := by
  decide +kernel

def withOrdinaryTestRows517 (rows : List Equation) : I72.State :=
  ⟨{mergeFixtureCore517 with current :=
    {mergeFixtureCore517.current with ordinary := {mergeFixtureCore517.current.ordinary with equations := rows}}},
    ⟨fun _ _ _ _ => none⟩⟩

def rootCycleWhole517 : I72.State :=
  withOrdinaryTestRows517 (wholeFixtureRows517 ++ [⟨30,.variant 91 (.variable 10)⟩])

def inUnvisitedArmOnly517 : I72.State :=
  withOrdinaryTestRows517 (wholeFixtureRows517 ++ [⟨40,.variant 92 (.variable 40)⟩])

theorem raw_root_cycle_still_beats_plain_merge_but_its_unvisited_arm_is_not_a_new_veto517 :
    (readPhysicalTaggedWhole517 rootCycleWhole517 mergeFixtureRequest517 threeBinderWire517.rows fixtureTag517).isSome = true ∧
    checkLocalPlainWholeReport517 rootCycleWhole517 mergeFixtureRequest517
      actualLocalWholeReport517 localWholePhysicalWitness517 = false ∧
    checkLocalPlainWholeReport517 inUnvisitedArmOnly517 mergeFixtureRequest517
      actualLocalWholeReport517 localWholePhysicalWitness517 = true := by
  decide +kernel

theorem whole_noninteger_union_is_the_translated_plain_capture_value_in_the_actual_model517 :
    Equivalent
      (value (wholePlainModelEnvironment517 threeBinderTree517 ⟨30,31,32⟩ mergeFixtureModel517) .actual
        (normalizedPlainPayloadCode517 threeBinderTree517))
      fixtureWholeTy517 := by
  exact the_same_literal_full_capture_is_read_in_each_original_model_mode517
    threeBinderTree517 ⟨30,31,32⟩ mergeFixtureModel517 .actual

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
