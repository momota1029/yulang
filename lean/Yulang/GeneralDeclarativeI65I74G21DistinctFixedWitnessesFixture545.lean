import Yulang.GeneralDeclarativeI65I74G21ExecutableJointEffectFailures545
import Yulang.GeneralDeclarativeI65I74G21OneOccurrenceNoSeparator545

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence)

def cyclingNegativeQueries : Constraints :=
  [(.free 0,.free 1),(.free 1,.free 2),(.free 2,.free 0)]

def twoAnchorTable : List (List Occurrence) := [[anchorPoint,(42,[8])]]
def threeAnchorTable : List (List Occurrence) := [[anchorPoint,(42,[8]),(43,[8])]]

theorem each_cyclic_counterquery_is_true_as_an_individual_refutation_on_one_marker :
    decideRows (supportedProfiles oneAnchorTable) oneAnchorBounds (.free 0,.free 1) = .refuted ∧
    decideRows (supportedProfiles oneAnchorTable) oneAnchorBounds (.free 1,.free 2) = .refuted ∧
    decideRows (supportedProfiles oneAnchorTable) oneAnchorBounds (.free 2,.free 0) = .refuted := by decide

theorem one_and_two_indistinguishable_markers_cannot_realize_three_jointly_but_three_can :
    recognizeJointFailures oneAnchorTable oneAnchorBounds cyclingNegativeQueries = false ∧
    recognizeJointFailures twoAnchorTable oneAnchorBounds cyclingNegativeQueries = false ∧
    recognizeJointFailures threeAnchorTable oneAnchorBounds cyclingNegativeQueries = true := by decide

theorem the_three_compatible_witnesses_can_be_read_back_as_one_actual_joint_counterfit :
    ∃ r, materializeJointFailures threeAnchorTable oneAnchorBounds cyclingNegativeQueries = some r ∧
      fits oneAnchorBounds r (supportRows threeAnchorTable) ∧
      ∀ q ∈ cyclingNegativeQueries, ¬ Common.rowLe (q.1.rows r (supportRows threeAnchorTable))
        (q.2.rows r (supportRows threeAnchorTable)) := by
  obtain ⟨r,g⟩ := (executable_joint_witness_materializes_exactly_when_joint_refutation_is_true
    threeAnchorTable oneAnchorBounds cyclingNegativeQueries).mpr
      one_and_two_indistinguishable_markers_cannot_realize_three_jointly_but_three_can.2.2
  exact ⟨r,g,a_materialized_joint_refutation_replays_every_failure_in_the_same_real_assignment g⟩

end Yulang.G21OriginalKind535.FixedEffect545
