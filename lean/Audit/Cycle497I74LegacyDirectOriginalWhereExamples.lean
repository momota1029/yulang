import Yulang.GeneralDeclarativeI65I74LegacyDirectOriginalWhere497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (liftProblem FullProblem)
open Checker408 (Problem)

def legacyFixtureOrigins497 : List Origin := ⟨17,[95],.ordinary .emptyRecord⟩ :: pointOrigins
def legacyFixture497 : Problem :=
  (sourceBuild [offRole,original] pointRaw legacyFixtureOrigins497 [68] ⟨0,0,0⟩).get rfl
def legacyFixtureFull497 : FullProblem := liftProblem legacyFixture497
def legacyFixtureOldWire497 : OpenWire := ⟨1,⟨[0,1,2],[0,1,1]⟩⟩
def legacyFixtureNewWire497 : OriginalAvailabilityWire497 :=
  ⟨0,(1,1,1),.delayed,⟨1,66,[68,0],2,2,2⟩⟩
def legacyIndependentInt497 : Table := ⟨[intRow 1],[],[]⟩

theorem same_old_verified_x4_accepts_the_exact_new_delayed_wire_at_offset_positions497 :
    OpenTail414.check legacyFixture497 pendingReport (.openTail legacyFixtureOldWire497) = true ∧
    checkDirectOriginalWhereWire497 legacyFixtureFull497 legacyIndependentInt497
      (.availability legacyFixtureNewWire497) = true ∧
    checkDirectOriginalWhereWire497 legacyFixtureFull497 legacyIndependentInt497
      (.availability {legacyFixtureNewWire497 with state := .ready}) = false ∧
    checkDirectOriginalWhereWire497 legacyFixtureFull497 legacyIndependentInt497
      (.availability {legacyFixtureNewWire497 with originIndices := (0,0,0)}) = false ∧
    checkDirectOriginalWhereWire497 legacyFixtureFull497 legacyIndependentInt497
      (.availability {legacyFixtureNewWire497 with whereDigest := {legacyFixtureNewWire497.whereDigest with ordinal := 0}}) = false := by
  decide +kernel

theorem old_existence_of_pending_does_not_produce_independent_int_evidence497 :
    OpenTail414.check legacyFixture497 pendingReport (.openTail legacyFixtureOldWire497) = true ∧
    checkDirectOriginalWhereWire497 legacyFixtureFull497 ⟨[],[],[]⟩
      (.availability legacyFixtureNewWire497) = false := by decide +kernel

#print axioms actual_singleton_legacy_candidate_has_a_computed_authored_ordinal497
#print axioms legacy_x4_produces_a_direct_delayed_wire_at_the_actual_index497
#print axioms same_old_verified_x4_accepts_the_exact_new_delayed_wire_at_offset_positions497
#print axioms old_existence_of_pending_does_not_produce_independent_int_evidence497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
