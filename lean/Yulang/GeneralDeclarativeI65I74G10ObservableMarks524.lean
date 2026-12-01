import Yulang.GeneralDeclarativeI65I74G10SignedElection524
import Yulang.GeneralDeclarativeI65I74G10OriginalHeadCatalogue524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open GeneralDeclarations (Declaration)

/-- Exactly the observations used at G10 head-election time. A missing
read is observable separately from a genuinely supplied defer.
Proof objects, placement and output encodings are not compared. -/
def SameG10LocalMarks524 {p : FullProblem} {s : SourceLedger502 p}
    (a b : G09OriginalReader522 s) : Prop :=
  ∀ i raw d (atSite : OriginalRosterCell485 p i (raw,d)),
    (a i raw d atSite).map markOfAssessment524 = (b i raw d atSite).map markOfAssessment524

theorem the_original_g10_mark_judgment_transports_across_equal_actual_local_observations524
    {p : FullProblem} {s : SourceLedger502 p} {a b : G09OriginalReader522 s}
    (same : SameG10LocalMarks524 a b) {i ds marks} (before : OriginalMarks524 a i ds marks) :
    OriginalMarks524 b i ds marks := by
  induction before with
  | nil => exact .nil
  | @cons i raw d ds previous m rest seat seen marked _ ih =>
    have markEq := (marks_reflect_positive_source_evidence524 ..).mpr marked
    have observed : (b i raw d seat).map markOfAssessment524 = some m := by
      rw [←same i raw d seat,seen,Option.map_some,markEq]
    obtain ⟨newEvidence,replayed,newMark⟩ := Option.map_eq_some_iff.mp observed
    exact .cons seat replayed ((marks_reflect_positive_source_evidence524 ..).mp newMark) ih

theorem g10_reread_has_the_same_full_physical_marks_including_refusal_under_local_observation_equality524
    {p : FullProblem} {s : SourceLedger502 p} {a b : G09OriginalReader522 s}
    (same : SameG10LocalMarks524 a b) (i : Nat) (ds : List Declaration) :
    readOriginalMarks524 a i ds = readOriginalMarks524 b i ds := by
  cases h : readOriginalMarks524 a i ds with
  | none =>
    cases later : readOriginalMarks524 b i ds with
    | none => rfl
    | some marks =>
      have rebuilt := the_original_g10_mark_judgment_transports_across_equal_actual_local_observations524
        (fun j raw d site => (same j raw d site).symm)
        ((read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mp later)
      have computed := (read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mpr rebuilt
      rw [h] at computed
      exact computed
  | some marks =>
    have transfer := the_original_g10_mark_judgment_transports_across_equal_actual_local_observations524 same
      ((read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mp h)
    exact ((read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mpr transfer).symm

theorem g10_check_and_head_election_depend_on_marks_and_gate_not_source_proof_objects524
    {p : FullProblem} {s : SourceLedger502 p} {a b : G09OriginalReader522 s}
    (same : SameG10LocalMarks524 a b) (gate : Option PreElection485) (marks : List MarkedSeat524) :
    checkOriginalMarks524 a marks = checkOriginalMarks524 b marks ∧
    electOriginalSeat524 a gate = electOriginalSeat524 b gate := by
  have found := g10_reread_has_the_same_full_physical_marks_including_refusal_under_local_observation_equality524
    same 0 (visible485 p)
  constructor
  · simp [checkOriginalMarks524,found]
  · simp [electOriginalSeat524,found]

theorem reordering_a_supplied_plain_frame_catalogue_preserves_all_candidate_marks_and_no_read524
    {p : FullProblem} (s : SourceLedger502 p) {left right : List (PlainFrameInput524 p)}
    (perm : left.Perm right) (other : G09OriginalReader522 s) :
    SameG10LocalMarks524 (automaticPlainOrGuarded524 s left other)
      (automaticPlainOrGuarded524 s right other) := by
  intro i raw d seat
  have candidate : (automaticPlainCatalogue524 s left raw d).isSome =
    (automaticPlainCatalogue524 s right raw d).isSome := by
    simp only [automaticPlainCatalogue524,List.isSome_findSome?]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,perm.mem_iff]
  cases external : other i raw d seat with
  | some obs => simp [automaticPlainOrGuarded524,external]
  | none =>
    cases a : automaticPlainCatalogue524 s left raw d <;>
      cases b : automaticPlainCatalogue524 s right raw d <;>
      simp [a,b] at candidate ⊢ <;>
      simp [automaticPlainOrGuarded524,external,a,b,markOfAssessment524]

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
