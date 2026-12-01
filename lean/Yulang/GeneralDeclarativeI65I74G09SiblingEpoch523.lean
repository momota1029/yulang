import Yulang.GeneralDeclarativeI65I74G09ActualSiblingPass523
import Yulang.GeneralDeclarativeI65I74G09IndependentSignedContract522

namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open WholeMerge517 (gateOpenRoster519)
open CandidateTape485 (visible485 CandidateVisitKey485 G05SignedReceipt489)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

def PhysicalBatchAlreadyRetained523 (p : FullProblem)
    (rows : List (RetainedEquation p.state.base)) : Prop :=
  ∀ w ∈ rows, ∃ retained ∈ p.state.retained, decodeRowWrite509 retained = decodeRowWrite509 w

/-- A file-boundary flag comes from outside this checker, never from
the report. A missing or changed sibling batch is not a final
language diagnostic. This scope tracks only typed retained writes. -/
def g09EpochFromRetainedRows523 (p : FullProblem) (atFileEnd : Bool)
    (rows : List (RetainedEquation p.state.base)) : G09Epoch522 :=
  if atFileEnd && (novelG09Rows523 p rows).isEmpty then .stableFileEnd else .provisional

theorem g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523
    (p : FullProblem) (atFileEnd : Bool) (rows : List (RetainedEquation p.state.base)) :
    g09EpochFromRetainedRows523 p atFileEnd rows = .stableFileEnd ↔
      atFileEnd = true ∧ PhysicalBatchAlreadyRetained523 p rows := by
  unfold g09EpochFromRetainedRows523 PhysicalBatchAlreadyRetained523
  rw [← an_actual_pass_has_no_novel_rows_iff_each_its_physical_writes_is_already_retained523 p rows]
  cases atFileEnd <;> cases hn : novelG09Rows523 p rows <;> simp

theorem repeating_the_same_verified_retained_batch_can_enter_only_the_file_end_epoch523
    (p : FullProblem) (atFileEnd : Bool) (rows : List (RetainedEquation p.state.base)) :
    g09EpochFromRetainedRows523 (applyNovelG09Rows523 p rows) atFileEnd rows = .stableFileEnd ↔
      atFileEnd = true := by
  simp [g09EpochFromRetainedRows523,a_second_pass_of_the_same_exact_write_batch_does_not_extend_the_ledger523]

def checkG09AfterOriginalSiblingPass523 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : ReadActualEvents509 p) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (wire : ForestCode509) (atFileEnd : Bool) (readCandidates : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (claimed : List Nat) (r : Checker408.Result) : Bool :=
  match readG09SiblingRows523 read owner ownerSlot whereIdx wire with
  | none => false
  | some rows =>
    checkOriginalSignedG09Ambiguity522 readCandidates (g09EpochFromRetainedRows523 p atFileEnd rows)
      gd pos rel coords permit receipt claimed r

theorem successful_g09_with_a_replayed_sibling_pass_requires_its_independent_exact_source_and_no_change523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : ReadActualEvents509 p) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (wire : ForestCode509) (atFileEnd : Bool) (readCandidates : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (claimed : List Nat) (r : Checker408.Result)
    (accepted : checkG09AfterOriginalSiblingPass523 read owner ownerSlot whereIdx wire atFileEnd readCandidates
      gd pos rel coords permit receipt claimed r = true) :
    atFileEnd = true ∧ ∃ rows, OriginalG09SiblingRows523 read owner ownerSlot whereIdx rows ∧
      PhysicalBatchAlreadyRetained523 p rows ∧
      ∃ t : G09Roster522 s 0 (visible485 p), EveryOriginalG09CellRead522 readCandidates t ∧
        ExactG09Ambiguity522 t .stableFileEnd (gateOpenRoster519 p gd pos rel coords permit receipt) claimed r := by
  cases looked : readG09SiblingRows523 read owner ownerSlot whereIdx wire with
  | none => simp [checkG09AfterOriginalSiblingPass523,looked] at accepted
  | some rows =>
    simp only [checkG09AfterOriginalSiblingPass523,looked] at accepted
    obtain ⟨t,exactReads,exactReport⟩ :=
      (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522 ..).mp accepted
    have epoch := (g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523 ..).mp exactReport.1
    exact ⟨epoch.1,rows,a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523 read owner ownerSlot whereIdx wire rows looked,
      epoch.2,t,exactReads,⟨rfl,exactReport.2⟩⟩

theorem each_independent_replayed_sibling_slice_and_exact_candidate_report_has_a_valid_finite_wire523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : ReadActualEvents509 p) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (readCandidates : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (claimed : List Nat) (r : Checker408.Result) :
    (∃ wire, checkG09AfterOriginalSiblingPass523 read owner ownerSlot whereIdx wire atFileEnd readCandidates
      gd pos rel coords permit receipt claimed r = true) ↔
    atFileEnd = true ∧ ∃ rows, OriginalG09SiblingRows523 read owner ownerSlot whereIdx rows ∧
      PhysicalBatchAlreadyRetained523 p rows ∧
      ∃ t : G09Roster522 s 0 (visible485 p), EveryOriginalG09CellRead522 readCandidates t ∧
        ExactG09Ambiguity522 t .stableFileEnd (gateOpenRoster519 p gd pos rel coords permit receipt) claimed r := by
  constructor
  · rintro ⟨wire,ok⟩
    exact successful_g09_with_a_replayed_sibling_pass_requires_its_independent_exact_source_and_no_change523
      read owner ownerSlot whereIdx wire atFileEnd readCandidates gd pos rel coords permit receipt claimed r ok
  · rintro ⟨fileEnd,rows,original,stored,t,candidate,report⟩
    obtain ⟨wire,replay⟩ := (every_independently_addressed_g09_sibling_pass_has_a_finite_original_reader_wire523 ..).mpr original
    have phase := (g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523 ..).mpr ⟨fileEnd,stored⟩
    have accepted :=
      (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522
        readCandidates .stableFileEnd gd pos rel coords permit receipt claimed r).mpr ⟨t,candidate,report⟩
    exact ⟨wire,by simpa only [checkG09AfterOriginalSiblingPass523,replay,phase] using accepted⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
