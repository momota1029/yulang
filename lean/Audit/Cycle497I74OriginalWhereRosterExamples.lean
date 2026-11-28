import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497
import Yulang.GeneralDeclarativeI65I74OriginalWhereRosterExact497

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (liftProblem FullProblem)
open CandidateTape485 (OriginalRosterCell485)

def mixedRosterProblem497 : FullProblem :=
  liftProblem ((buildSpan tripletRows spanOrigins [offRole,original,decoy,sibling]).get rfl)
def swappedRosterProblem497 : FullProblem :=
  liftProblem ((buildSpan tripletRows spanOrigins [offRole,sibling,decoy,original]).get rfl)

def firstClaim497 : RawTailCandidateClaim493 := ⟨0,1,9,8,66⟩
def siblingClaim497 : RawTailCandidateClaim493 := ⟨2,3,9,13,71⟩
def siblingDigest497 : OriginalWhereDigest496 := {literalDigest with ordinal := 3, clause := 71}
def firstSwapClaim497 : RawTailCandidateClaim493 := ⟨0,1,9,13,71⟩
def thirdSwapClaim497 : RawTailCandidateClaim493 := ⟨2,3,9,8,66⟩

theorem both_actual_literals_read_their_discrete_authored_ordinals_and_clause_ids497 :
    decodeOriginalTail497 mixedRosterProblem497 (spanClaim.names .lower) 0 = some firstClaim497 ∧
    decodeOriginalTail497 mixedRosterProblem497 (spanClaim.names .lower) 1 = none ∧
    decodeOriginalTail497 mixedRosterProblem497 (spanClaim.names .lower) 2 = some siblingClaim497 ∧
    decodeOriginalTail497 mixedRosterProblem497 (spanClaim.names .lower) 3 = none ∧
    decodeOriginalTail497 swappedRosterProblem497 (spanClaim.names .lower) 0 = some firstSwapClaim497 ∧
    decodeOriginalTail497 swappedRosterProblem497 (spanClaim.names .lower) 2 = some thirdSwapClaim497 := by
  decide +kernel

theorem two_local_delays_preserve_decoy_and_offrole_ordinal_gap497 :
    inspectOriginalWhereRoster497 mixedRosterProblem497 spanClaim (tripletTable []) =
      .roster [some ⟨1,original,some (firstClaim497,some (.lowerDelayed literalDigest))⟩,
        some ⟨2,decoy,none⟩,
        some ⟨3,sibling,some (siblingClaim497,some (.lowerDelayed siblingDigest497))⟩] := by
  decide +kernel

theorem after_exact_release_both_local_findings_keep_their_own_literal_site497 :
    inspectOriginalWhereRoster497 mixedRosterProblem497 spanClaim (tripletTable [77]) =
      .roster [some ⟨1,original,some (firstClaim497,some (.lowerReady literalDigest))⟩,
        some ⟨2,decoy,none⟩,
        some ⟨3,sibling,some (siblingClaim497,some (.lowerReady siblingDigest497))⟩] := by
  decide +kernel

theorem absent_center_evidence_leaves_distinct_unreported_and_outside_cells497 :
    inspectOriginalWhereRoster497 mixedRosterProblem497 spanClaim (tripletTable [] false) =
      .roster [some ⟨1,original,some (firstClaim497,none)⟩,
        some ⟨2,decoy,none⟩,
        some ⟨3,sibling,some (siblingClaim497,none)⟩] := by
  decide +kernel

def invalidMembership497 : Table := ⟨[intRow 143],[],[]⟩

theorem true_root_cycle_preempts_bad_table_and_its_whole_menu497 :
    inspectOriginalWhereRoster497 rawCycleProblem spanClaim invalidMembership497 =
      .rawRootCycle ∧
    inspectOriginalWhereRoster497 mixedRosterProblem497 spanClaim invalidMembership497 =
      .malformedPhysicalTable := by
  decide +kernel

theorem recognized_claim_recovers_the_original_role_filtered_and_authored_slots497 :
    OriginalRosterCell485 mixedRosterProblem497 2 (3,sibling) := by
  apply (CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 ..).mp
  decide +kernel

#print axioms both_actual_literals_read_their_discrete_authored_ordinals_and_clause_ids497
#print axioms two_local_delays_preserve_decoy_and_offrole_ordinal_gap497
#print axioms after_exact_release_both_local_findings_keep_their_own_literal_site497
#print axioms absent_center_evidence_leaves_distinct_unreported_and_outside_cells497
#print axioms true_root_cycle_preempts_bad_table_and_its_whole_menu497
#print axioms recognized_claim_recovers_the_original_role_filtered_and_authored_slots497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
