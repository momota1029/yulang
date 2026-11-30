import Yulang.GeneralDeclarativeI65I74G10MixedHeadProducer524
import Yulang.GeneralDeclarativeI65I74G08MixedFrozenFixture521

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485
open ResidualScope508 (readOriginalEventTable509)

def realMixedFrameInput524 : PlainFrameInput524 frozenMixedProblem521 :=
  ⟨frozenMixedFrame521,frozen_mixed_parent_is_a_real_ready_source_declaration521⟩

def producedRealMixedWires524 (known : Bool) : Option (List FrozenGroupWire521) :=
  synthesizeMixedGroupTape524 (frozenMixedLedger521 known) frozenMixedFrame521 0 0
    frozenMixedRequest521.demand.arguments.length

def realMixedHeadReader524 (known : Bool) : G09OriginalReader522 (frozenMixedLedger521 known) :=
  readFromMixedFrameCatalogue524 (frozenMixedLedger521 known) [realMixedFrameInput524]

def laneNumber524 : FrozenGroupReport521 → Nat
  | .inl p => 2*p.localReport.argument
  | .inr n => 2*n.argument+1

theorem actual_mixed_source_computes_plain_then_nonpoint_native_with_no_input_receipts524 :
    (producedRealMixedWires524 true).map (fun packets =>
      (packets.map (fun packet => laneNumber524 packet.1),packets.map Prod.snd)) =
        some ([0,3],[[30,31,32,0],[31,32,61,70,62]]) ∧
    (producedRealMixedWires524 false).isSome = false := by
  decide +kernel

theorem the_real_heterogeneous_g10_head_has_its_unique_original_seat_not_a_compressed_one524 :
    checkOriginalMarks524 (realMixedHeadReader524 true) [⟨⟨0,1,91⟩,.matched⟩] = true ∧
    electOriginalSeat524 (realMixedHeadReader524 true) (some (.allSafe [1])) = some ⟨0,1,91⟩ ∧
    electOriginalSeat524 (realMixedHeadReader524 true) (some (.allSafe [0])) = none ∧
    (readOriginalMarks524 (realMixedHeadReader524 false) 0 (visible485 frozenMixedProblem521)).isSome = false := by
  decide +kernel

theorem the_computed_real_mixed_packets_feed_the_old_where_and_two_distinct_original_b6_outputs524 :
    (producedRealMixedWires524 true).map (fun packets =>
      checkFrozenGroupBodyReport521 (frozenMixedLedger521 true) frozenMixedFrame521
        frozen_mixed_parent_is_a_real_ready_source_declaration521.identified 0 packets
        (readOriginalEventTable509 frozenMixedPhysicalChildren521) frozenMixedExpectedReport521
        literalWhereCode518) = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
