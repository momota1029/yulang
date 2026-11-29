import Yulang.GeneralDeclarativeI65I74G09OriginalSourceTape522
import Yulang.GeneralDeclarativeI65I74X6AmbiguousEntry417
import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519

set_option maxHeartbeats 39000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open CandidateTape485
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

def checkOriginalSignedG09Ambiguity522 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (epoch : G09Epoch522)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (claimed : List Nat) (r : Checker408.Result) : Bool :=
  match readG09OriginalRoster522 read 0 (visible485 p) with
  | none => false
  | some t => checkStableG09Ambiguity522 t epoch
      (gateOpenRoster519 p gd pos rel coords permit receipt) claimed r

theorem the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (epoch : G09Epoch522)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (claimed : List Nat) (r : Checker408.Result) :
    checkOriginalSignedG09Ambiguity522 read epoch gd pos rel coords permit receipt claimed r = true ↔
      ∃ t : G09Roster522 s 0 (visible485 p), EveryOriginalG09CellRead522 read t ∧
        ExactG09Ambiguity522 t epoch (gateOpenRoster519 p gd pos rel coords permit receipt) claimed r := by
  constructor
  · intro yes
    cases found : readG09OriginalRoster522 read 0 (visible485 p) with
    | none => simp [checkOriginalSignedG09Ambiguity522,found] at yes
    | some t =>
      exact ⟨t,an_accepted_original_g09_tape_used_each_actual_slot_without_filling_any_missing_assessment522 read t found,
        (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp
          (by simpa [checkOriginalSignedG09Ambiguity522,found] using yes)⟩
  · rintro ⟨t,complete,exact⟩
    have found := independently_read_original_assessments_replay_the_same_whole_candidate_list_in_order522 read t complete
    simp only [checkOriginalSignedG09Ambiguity522,found]
    exact (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mpr exact

theorem g09_never_overrides_an_independently_authorized_actual_required_k2_return522
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (epoch : G09Epoch522)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (claimed : List Nat) (r : Checker408.Result)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (recur : IndependentOpenReturn519 p gd pos rel coords Allowed i.val) :
    checkOriginalSignedG09Ambiguity522 read epoch gd pos rel coords permit receipt claimed r = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨t,_,exact⟩ :=
    (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522 ..).mp accepted
  have safe := exact.2.2.1
  cases seen : readOpenSignedRoster519 p gd pos rel coords permit receipt with
  | none => simp [gateOpenRoster519,seen] at safe
  | some bits =>
    have scope := the_open_signed_roster_is_exact_for_every_independent_original_return519
      p gd pos rel coords permit receipt Allowed lawful seen
    obtain ⟨ord,d,flag,seat,atBit,fact⟩ := scope.2 i
    have ok : flag = true := fact.mpr recur
    have isRecursive := (every_real_positive_is_kept_before_any_election485 bits ord
      (List.mem_of_getElem? (ok ▸ atBit))).1
    rw [gateOpenRoster519,seen,Option.map_some,isRecursive] at safe
    cases safe

theorem an_ambiguous_diagnostic_does_not_materialize_any_associated_output_or_where_write522
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (epoch : G09Epoch522)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (claimed : List Nat) (r : Checker408.Result)
    (accepted : checkOriginalSignedG09Ambiguity522 read epoch gd pos rel coords permit receipt claimed r = true) :
    r = X6Ambiguous417.report417 := by
  obtain ⟨_,_,h⟩ :=
    (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522 ..).mp accepted
  obtain ⟨tree,verdict,writes⟩ := h.2.2.2.2.2.2
  cases r
  simp only at tree verdict writes
  subst_vars
  rfl

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
