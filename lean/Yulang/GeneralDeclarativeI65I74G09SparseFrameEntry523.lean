import Yulang.GeneralDeclarativeI65I74G09SparseFrameDepth523

set_option maxHeartbeats 58000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open WholeMerge517 (gateOpenRoster519)
open CandidateTape485 (visible485 CandidateVisitKey485 G05SignedReceipt489)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

def checkG09FromSparseSiblingFrames523 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) : Bool :=
  match produceG09SparseSiblingFramePass523 frames owner ownerSlot whereIdx with
  | none => false
  | some wire => checkG09AfterOriginalSiblingPass523 (readEventFromActualFrameTable509 frames)
      owner ownerSlot whereIdx wire atFileEnd read gd pos rel coords permit receipt ids r

/-- Unlike realization of the entire table, only the owner and the
independently addressed original siblings need to have B6 outputs
here. The original ordinals remain uncontracted. The distinct-key
finite adapter is not a language prejudice against repeated proofs. -/
theorem g09_sparse_b6_is_exact_for_its_actual_reachable_frame_slice523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) :
    checkG09FromSparseSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd
      read gd pos rel coords permit receipt ids r = true ↔
    checkDistinctG09OriginalFrames523 frames = true ∧ atFileEnd = true ∧
      ∃ rows, OriginalG09SiblingRows523 (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx rows ∧
        PhysicalBatchAlreadyRetained523 p rows ∧
          ∃ t : G09Roster522 s 0 (visible485 p), EveryOriginalG09CellRead522 read t ∧
            ExactG09Ambiguity522 t .stableFileEnd (gateOpenRoster519 p gd pos rel coords permit receipt) ids r := by
  constructor
  · intro h
    cases made : produceG09SparseSiblingFramePass523 frames owner ownerSlot whereIdx with
    | none => simp [checkG09FromSparseSiblingFrames523,made] at h
    | some w =>
      have distinct : checkDistinctG09OriginalFrames523 frames = true := by
        cases s : checkDistinctG09OriginalFrames523 frames with
        | false => simp [produceG09SparseSiblingFramePass523,s] at made
        | true => rfl
      simp only [checkG09FromSparseSiblingFrames523,made] at h
      exact ⟨distinct,successful_g09_with_a_replayed_sibling_pass_requires_its_independent_exact_source_and_no_change523
        (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx w atFileEnd
        read gd pos rel coords permit receipt ids r h⟩
  · rintro ⟨distinct,atEnd,batch,source,quiet,t,complete,result⟩
    obtain ⟨wire,built,found⟩ :=
      the_sparse_frame_pass_finds_every_independently_addressed_slice_without_realizing_unrelated_b6_523
        frames distinct owner ownerSlot whereIdx batch source
    have phase := (g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523 ..).mpr ⟨atEnd,quiet⟩
    have ok := (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522
      read .stableFileEnd gd pos rel coords permit receipt ids r).mpr ⟨t,complete,result⟩
    simpa only [checkG09FromSparseSiblingFrames523,built,checkG09AfterOriginalSiblingPass523,found,phase] using ok

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
