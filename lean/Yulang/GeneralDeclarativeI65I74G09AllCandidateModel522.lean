import Yulang.GeneralDeclarativeI65I74G09OriginalIdentity522
import Yulang.GeneralDeclarativeI65I74G09SignedAmbiguity522
import Yulang.GeneralDeclarativeI65I74G08AttachedHeadMeaning518

set_option maxHeartbeats 45000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open CandidateTape485 (OriginalRosterCell485 visible485 PreElection485)
open GeneralDeclarativeI65 (HeadModel source_head_sound)
open GeneralDeclarations (Declaration)

def G09CandidateMeaning522 {p : FullProblem} {s : SourceLedger502 p} {i raw d}
    (a : Assessment522 s i raw d) (m : I72.Model) : Prop :=
  match a with
  | .originalMatch (.legacy old) => HeadModel p.old.state.core m p.old.root d old.head
  | .originalMatch (.wholePlain plain) =>
    ∀ k : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 plain.frame m k.val
  | .groupedMatch g =>
    ∀ k : Fin p.old.root.demand.arguments.length,
      ∃ r : FrozenGroupReport521, g.reports[k.val]? = some r ∧
        ∃ packet : G08GroupAtFrame521 s g.frame i k.val r, GroupAtFrameMeaning521 packet m
  | .rigidMiss _ | .guardedMiss _ | .waiting _ => False

theorem every_positive_assessment_has_its_original_input_meaning_in_every_single_old_model522
    {p : FullProblem} {s : SourceLedger502 p} {i raw d} (a : Assessment522 s i raw d)
    (m : I72.Model) (fit : Fits p.old.state m) (hit : a.isMatch = true) : G09CandidateMeaning522 a m := by
  cases a with
  | originalMatch original =>
    cases original with
    | legacy old => exact source_head_sound old.head m fit
    | wholePlain plain =>
      exact all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518 plain.completeHead m fit
  | groupedMatch g =>
    intro k
    have within : k.val < g.reports.length := g.actualCount.symm ▸ k.isLt
    let r := g.reports[k.val]'within
    have here : g.reports[k.val]? = some r := List.getElem?_eq_getElem within
    have seenMeaning := every_independently_read_argument_from_the_mixed_group_tape_has_original_meaning_in_an_old_fit521
      g.tape m fit k.val here
    rw [Nat.zero_add] at seenMeaning
    exact ⟨r,here,seenMeaning⟩
  | rigidMiss _ => cases hit
  | guardedMiss _ => cases hit
  | waiting _ => cases hit

theorem all_claimed_distinct_candidates_fit_the_same_old_model_without_requiring_any_postwrite_model522
    {p : FullProblem} {s : SourceLedger502 p} (t : G09Roster522 s 0 (visible485 p))
    (epoch : G09Epoch522) (gate : Option PreElection485) (claimed : List Nat) (report : Checker408.Result)
    (accepted : checkStableG09Ambiguity522 t epoch gate claimed report = true) :
    ∀ m : I72.Model, FitsFull p.state m →
      ∀ id ∈ claimed, ∃ (i raw : Nat) (d : Declaration) (a : Assessment522 s i raw d),
        OriginalRosterCell485 p i (raw,d) ∧ d.id = id ∧ G09CandidateMeaning522 a m := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ :=
    (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp accepted
  intro m fit id found
  obtain ⟨i,raw,d,a,_,original,identified,hit⟩ :=
    every_id_in_the_original_tapes_match_list_is_a_real_match_evidence_at_an_actual_slot522 t id
      (List.mem_eraseDups.mp found)
  exact ⟨i,raw,d,a,original,identified,
    every_positive_assessment_has_its_original_input_meaning_in_every_single_old_model522 a m fit.1 hit⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
