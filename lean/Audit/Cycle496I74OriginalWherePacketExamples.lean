import Yulang.GeneralDeclarativeI65I74OriginalWherePacket496
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach)

def foreignLowerConstructor496 : Equation := ⟨2,.primitive .emptyRecord []⟩
def fakeAuthoredWherePacket496 : Table :=
  let actual := tripletReportTable496 []
  {actual with authored := foreignLowerConstructor496 :: actual.authored}
def fakeProducedWherePacket496 : Table :=
  let actual := tripletReportTable496 []
  {actual with produced := (foreignLowerConstructor496,890) :: actual.produced}

theorem membership_guard_prevents_an_unretained_row_from_making_the_actual_where_ready496 :
    let p := tripletAliasFull495 99
    let a := spanClaim494
    let c := spanMenuClaim494
    checkOriginalWhereReport496 p a c fakeAuthoredWherePacket496 (.lowerReady realWhereDigest496) = true ∧
    originalWherePacketReport496 p a c fakeAuthoredWherePacket496 = none ∧
    originalWherePacketReport496 p a c fakeProducedWherePacket496 = none ∧
    checkOriginalWherePacketReport496 p a c (tripletReportTable496 []) (.lowerDelayed realWhereDigest496) = true ∧
    checkOriginalWherePacketReport496 p a c (tripletReportTable496 [77]) (.lowerReady realWhereDigest496) = true :=
  by decide +kernel

theorem invalid_provenance_packet_cannot_block_existing_raw_root_priority496 :
    let p := rawCycleLocalProblem496
    let a := spanClaim494
    let c := spanMenuClaim494
    (attach p.old.state.core.current.ordinary fakeAuthoredWherePacket496).isSome = false ∧
    checkOriginalWherePacketReport496 p a c fakeAuthoredWherePacket496 .rawRootCycle = true ∧
    checkOriginalWherePacketReport496 p a c fakeAuthoredWherePacket496
      (.lowerDelayed realWhereDigest496) = false := by decide +kernel

#print axioms attachment_membership_guard_is_exact496
#print axioms no_attachment_is_necessary_for_the_actual_raw_cycle496
#print axioms packet_original_where_is_exact_off_raw_root_cycle496
#print axioms bad_physical_attachment_is_not_a_local_pending_or_mismatch496
#print axioms membership_guard_prevents_an_unretained_row_from_making_the_actual_where_ready496
#print axioms invalid_provenance_packet_cannot_block_existing_raw_root_priority496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
