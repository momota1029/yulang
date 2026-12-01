import Yulang.GeneralDeclarativeI65I74G09FrameCatalogue523
import Yulang.GeneralDeclarativeI65I74G09SiblingAmbiguityProducer523

set_option maxHeartbeats 55000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open CandidateTape485
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

def emitG09FromOriginalSiblingFrames523 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) : Option (List Nat × Checker408.Result) := do
  let t ← readG09OriginalRoster522 read 0 (visible485 p)
  if checkG09FromOriginalSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd read
      gd pos rel coords permit receipt t.canonicalIds X6Ambiguous417.report417 then
    some (t.canonicalIds,X6Ambiguous417.report417)
  else none

theorem every_accepted_original_frame_g09_diagnostic_is_the_one_computed_from_actual_original_ids523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) :
    emitG09FromOriginalSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd read
      gd pos rel coords permit receipt = some (ids,r) ↔
    checkG09FromOriginalSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd read
      gd pos rel coords permit receipt ids r = true := by
  constructor
  · intro emitted
    obtain ⟨t,_,out⟩ := Option.bind_eq_some_iff.mp emitted
    by_cases ok : checkG09FromOriginalSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd read
        gd pos rel coords permit receipt t.canonicalIds X6Ambiguous417.report417 = true
    · have eq : (t.canonicalIds,X6Ambiguous417.report417) = (ids,r) := Option.some.inj
        (by simpa only [ok,ite_true] using out)
      have sameIds : t.canonicalIds = ids := congrArg Prod.fst eq
      have sameReport : X6Ambiguous417.report417 = r := congrArg Prod.snd eq
      rwa [sameIds,sameReport] at ok
    · simp [ok] at out
  · intro accepted
    obtain ⟨_,_,_,_,_,_,_,t,complete,h⟩ :=
      (g09_from_authored_sibling_frames_is_exact_for_actual_b6_replay_and_the_source_verdict523 ..).mp accepted
    have raw := independently_read_original_assessments_replay_the_same_whole_candidate_list_in_order522 read t complete
    obtain ⟨_,_,_,_,_,hi,ht,hv,hw⟩ := h
    have exact : r = X6Ambiguous417.report417 := by
      cases r
      simp only at ht hv hw
      subst_vars
      rfl
    subst r
    subst ids
    simp [emitG09FromOriginalSiblingFrames523,raw,accepted]

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
