import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalSlotFixture518
import Yulang.GeneralDeclarativeI65I74G08GuardedOriginalModels520
import Yulang.GeneralDeclarativeI65I74G08OpenArgumentStart519

set_option maxHeartbeats 31000000
set_option maxRecDepth 49000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarations (Checked Declaration)
open GeneralDeclarativeI65 (WrittenJoinEvent381)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open CandidateTape485
open ResidualScope508 (readActualJoinedEvent510)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable readOriginalHead)

theorem the_exact_approved_nominal_positive_cannot_be_discarded_as_a_ready_outer_rival520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (event : WrittenJoinEvent381 p.old.state.core) (sameRequest : event.request = p.old.root)
    (checked : Checked (authoredRegistry p.old.state.core.current)) (witness : NominalWholeWitness517)
    {i ord d} (cell : OriginalRosterCell485 p i (ord,d)) {verdict : ActualCandidateAssessment518 p rows ord d}
    (read : readApprovedNominalAtOriginalSlot518 rows event sameRequest checked witness i ord d cell = some verdict)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ Nonempty (GuardedOuterRival520 s i ord d) := by
  rintro ⟨rival⟩
  obtain ⟨old,_oldRead,_ord,_ix,decl,_sameStatus⟩ :=
    a_nominal_candidate_at_a_visible_slot_retains_the_independently_chosen_old_joined_event518
      event sameRequest checked witness i ord d cell verdict read
  have positive : GeneralDeclarativeI65.AuthoredCandidate p.old.state.core p.old.root d :=
    decl ▸ (sameRequest ▸ old : ResidualScope508.ActualEventCell509 p p.old.root).2.origin.pick
  exact a_guarded_outer_rival_excludes_also_the_exact_legacy_named_joined_lane520 cell rival m fit
    ⟨positive.head⟩

namespace Fixture
open ResidualScope508.AuthoredJoinFixture510

theorem the_actually_approved_nominal_event_is_not_an_ordinary_prepared_structural_root520 :
    (readOriginalHead typedActualJoinProblem510.old ⟨0,0⟩).isSome = false ∧
    (actualJoinedRosterAssessment518 approvedActualNominalWitness517).map isOriginalLegacyAssessment518 = some true ∧
    (readApprovedNominalWhole517 (p:=typedActualJoinProblem510) actualOriginalJoin510
      actualJoinCheckedRegistry510 approvedActualNominalWitness517).map
      (fun e => (Check408.encodedEventWrites e.1).map
        (fun w => (w.occurrence,w.declarationOrdinal,w.outputOrdinal,w.target.target))) =
      some [([191,3],0,0,60)] := by
  decide +kernel

theorem no_position_table_can_convert_the_actual_approved_nominal_fixture_into_an_ordinary_open_start520
    {n : Nat} (gd : CheckedTable typedActualJoinProblem510.old.state.core.current)
    (pos : Positions n) (coord : Fin n) :
    readOriginalOpenStart519 typedActualJoinProblem510 gd pos 0 0 coord = none := by
  have raw : readOriginalHead typedActualJoinProblem510.old ⟨0,0⟩ = none := by
    have no := the_actually_approved_nominal_event_is_not_an_ordinary_prepared_structural_root520.1
    cases reads : readOriginalHead typedActualJoinProblem510.old ⟨0,0⟩ with
    | none => rfl
    | some head => simp [reads] at no
  unfold readOriginalOpenStart519
  split
  · rfl
  · simp [raw]

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
