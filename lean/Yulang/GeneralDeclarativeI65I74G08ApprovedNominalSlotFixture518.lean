import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalSlot518
import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalFixture517
import Yulang.GeneralDeclarativeI65I74G08PlainOnlyStructuralGate518

set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open ResidualScope508.AuthoredJoinFixture510
open CandidateTape485
open GeneralDeclarativeWitnessJoinedFixture357 (rootDecl)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)

theorem actual_nominal_declaration_has_the_original_zero_visible_and_raw_ordinals518 :
    OriginalRosterCell485 typedActualJoinProblem510 0 (0,rootDecl false) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)

def actualJoinedRosterAssessment518 (w : NominalWholeWitness517) :=
  readApprovedNominalAtOriginalSlot518 (p:=typedActualJoinProblem510) ([] : List Equation)
    actualOriginalJoin510 rfl actualJoinCheckedRegistry510 w 0 0 (rootDecl false)
    actual_nominal_declaration_has_the_original_zero_visible_and_raw_ordinals518

def isOriginalLegacyAssessment518 {p rows ord d} : ActualCandidateAssessment518 p rows ord d → Bool
  | .matched (.legacy _) => true
  | _ => false

theorem approved_nominal_whole_read_is_legacy_positive_at_the_actual_candidate_not_a_generated_plain_match518 :
    (actualJoinedRosterAssessment518 approvedActualNominalWitness517).map isOriginalLegacyAssessment518 = some true ∧
    (actualJoinedRosterAssessment518 splitActualNominalWitness517).isSome = false ∧
    (actualJoinedRosterAssessment518 {approvedActualNominalWitness517 with occurrence := [191,4]}).isSome = false := by
  decide +kernel

theorem approved_nominal_positive_stays_out_of_the_explicit_all_plain_gate518 :
    allCellsActualPlain518
      (ActualG08Roster518.cons actual_nominal_declaration_has_the_original_zero_visible_and_raw_ordinals518
        ((actualJoinedRosterAssessment518 approvedActualNominalWitness517).get (by decide +kernel : _)) .nil) = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
