import Yulang.GeneralDeclarativeI65I74G17FixtureSource531
import Yulang.GeneralDeclarativeI65I74G17LiteralEpisode531
import Yulang.GeneralDeclarativeI65I74PendingAssociatedAuthoredReopen434

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open LiteralPendingFixture531
open PendingAssociated434 (replay434 Replay434 OriginalPendingWhere434 AddedIndependentSource434
  independent_source_reopens_literal_head_without_releasing434
  independent_source_never_reuses_old_unfinished_pending_entry434)
open GeneralDeclarativeI65 (Origin)
open Checker408 (Problem)
open CommonRoleOutermostResolver (Result)
open GeneralDeclarativeLowerKnown321 (Ready Delayed)
open GeneralDeclarativeWitnessOrigins350 (support)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def oldActual531 : Replay434 (problem 8) :=
  (replay434 (problem 8) wire).get (by decide +kernel)

def actualEpisode531 : OriginalPendingWhere434 (problem 8).state (request 8) :=
  oldActual531.original

def oldTape531 := literalEpisodeTape531 actualEpisode531

def literalPendingReport531 :=
  exactReport531 (problem 8).state (request 8) oldTape531 0

theorem same_actual_original_episode_passes_both_old_and_new_checks531 :
    PendingAssociated434.check (problem 8) PendingAssociated434.pendingReport (.pendingAssociated wire) = true ∧
    checkScopedReport531 (problem 8).state (request 8) oldTape531 0 literalPendingReport531 = true ∧
    literalPendingReport531.verdict = .genuinePending ∧
    literalPendingReport531.shape = some .insideCycle := by
  have rawSafe : ¬ RootCycle (problem 8).state (request 8) := by
    rintro ⟨arg,_,cycle⟩
    exact PendingAssociated434.exact_literal_episode_has_no_raw_K2_at_any_site434 actualEpisode531.episode arg.lower cycle
  have yes := checked_literal_episode_is_exactly_inside_a_real_cycle531 actualEpisode531 rawSafe
  exact ⟨literal_R_child_pending_through_R17_434,
    (exact_pending_report_reflects_full_table_and_original_root_position531 ..).mpr rfl,yes.1,yes.2⟩

def actualNewAuthored531 : AddedIndependentSource434 actualEpisode531 (problem 8 [separatelyAuthored]).state :=
  ⟨separatelyAuthored,(by
    have same : [literalSeed] = [actualEpisode531.episode.seed] := actualEpisode531.episode.onlySeed
    change [literalSeed,separatelyAuthored] = [actualEpisode531.episode.seed,separatelyAuthored]
    rw [(List.cons.inj same).1]),by decide +kernel,(by decide +kernel),by
    have exactPair : (actualEpisode531.episode.key,actualEpisode531.episode.b) = (listCtor,8) := by
      decide +kernel
    exact congrArg (fun p : Nat × Nat => PendingAssociated434.sourceInput434 p.1 p.2) exactPair.symm,rfl⟩

def newAuthoredSite531 : PhysicalSite531 := ⟨[14],20,.argument,1,4⟩

theorem new_independent_root_is_a_real_separate_authored_read531 :
    Nonempty (AuthoredHeadReceipt531 (problem 8 [separatelyAuthored]).state newAuthoredSite531) :=
  ⟨⟨separatelyAuthored,rfl,rfl,rfl,.direct,listCtor,8,rfl⟩⟩

def resumedTape531 : SupportWire531 :=
  ⟨oldTape531.cells ++ [⟨newAuthoredSite531,.authored⟩],oldTape531.edges ++ [(0,4)]⟩

theorem actual_independent_authored_read_resumes_and_keeps_the_same_raw_equations531 :
    rawPending531 (problem 8 [separatelyAuthored]).state (request 8) resumedTape531.table 0 = .reopenHead ∧
    (problem 8 [separatelyAuthored]).state.core.current.ordinary =
      (problem 8).state.core.current.ordinary ∧
    Ready (support (PendingAssociated434.added_independent_source_attachment434 actualNewAuthored531))
      (request 8).demand ∧
    PendingAssociated434.check (problem 8 [separatelyAuthored]) PendingAssociated434.pendingReport
      (.pendingAssociated wire) = false := by
  exact ⟨by decide +kernel,actualNewAuthored531.keepRawGraph,
    (independent_source_reopens_literal_head_without_releasing434 actualNewAuthored531).1,
    independent_source_never_reuses_old_unfinished_pending_entry434 actualNewAuthored531 _ _⟩

theorem actual_unfinished_row_that_makes_a_raw_root_cycle_is_rejected_not_pending531 :
    RootCycle (problem 4).state (request 4) ∧
    rawPending531 (problem 4).state (request 4) oldTape531.table 0 = .rejectK2 ∧
    checkScopedReport531 (problem 4).state (request 4) oldTape531 0 literalPendingReport531 = false ∧
    PendingAssociated434.check (problem 4) Check408.rawReport rawWitness = true := by
  have existsRaw : RootCycle (problem 4).state (request 4) :=
    (check_raw_demand_cycle_exact496 ..).mp (by decide +kernel)
  refine ⟨existsRaw,(an_actual_root_K2_cannot_be_hidden_by_its_unfinished_origin531 ..).mpr existsRaw,
    ?_,same_unfinished_equation_creating_K2_uses_old_raw_first434.2⟩
  decide +kernel

def movedOriginalCell531 : Cell531 :=
  ⟨{ (outputSite531 actualEpisode531.parent actualEpisode531.out) with occurrence := [72,1] },.unfinished⟩

def movedOccurrenceTape531 : SupportWire531 :=
  ⟨oldTape531.cells.set 1 movedOriginalCell531,oldTape531.edges⟩

theorem same_slot_wrong_physical_occurrence_cannot_supply_pending531 :
    (movedOccurrenceTape531.cells[1]?.map (·.site.lower)) = (oldTape531.cells[1]?.map (·.site.lower)) ∧
    checkScopedReport531 (problem 8).state (request 8) oldTape531 0
      {literalPendingReport531 with tape := movedOccurrenceTape531} = false := by
  constructor
  · rfl
  · apply different_original_cell_tape_cannot_become_a_pending_report531
    decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
