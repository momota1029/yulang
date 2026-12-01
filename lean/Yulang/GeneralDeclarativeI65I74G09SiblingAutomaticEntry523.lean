import Yulang.GeneralDeclarativeI65I74G09SiblingWireDepth523

set_option maxHeartbeats 48000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open WholeMerge517 (gateOpenRoster519)
open CandidateTape485 (visible485 CandidateVisitKey485 G05SignedReceipt489)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

/-- The sibling wire is produced, not supplied by the report. The
already typed original-event table, complete candidate reader,
file-end signal and signed solver observations remain external. -/
def checkG09WithPhysicalSiblingTable523 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) : Bool :=
  match produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx with
  | none => false
  | some wire => checkG09AfterOriginalSiblingPass523 (readOriginalEventTable509 table)
      owner ownerSlot whereIdx wire atFileEnd read gd pos rel coords permit receipt ids r

theorem the_automatic_g09_sibling_entry_is_exact_for_its_independent_finite_physical_scope523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) :
    checkG09WithPhysicalSiblingTable523 table owner ownerSlot whereIdx atFileEnd read gd pos rel coords permit receipt ids r = true ↔
    checkDistinctActualSiblingRequests523 table = true ∧ atFileEnd = true ∧
      ∃ rows, OriginalG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx rows ∧
        PhysicalBatchAlreadyRetained523 p rows ∧
        ∃ t : G09Roster522 s 0 (visible485 p), EveryOriginalG09CellRead522 read t ∧
          ExactG09Ambiguity522 t .stableFileEnd (gateOpenRoster519 p gd pos rel coords permit receipt) ids r := by
  constructor
  · intro success
    cases built : produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx with
    | none => simp [checkG09WithPhysicalSiblingTable523,built] at success
    | some wire =>
      have ok : checkG09AfterOriginalSiblingPass523 (readOriginalEventTable509 table)
          owner ownerSlot whereIdx wire atFileEnd read gd pos rel coords permit receipt ids r = true := by
        simpa only [checkG09WithPhysicalSiblingTable523,built] using success
      have unique : checkDistinctActualSiblingRequests523 table = true := by
        cases seen : checkDistinctActualSiblingRequests523 table with
        | true => rfl
        | false => simp [produceG09SiblingPassFromPhysicalTable523,seen] at built
      exact ⟨unique,successful_g09_with_a_replayed_sibling_pass_requires_its_independent_exact_source_and_no_change523
        (readOriginalEventTable509 table) owner ownerSlot whereIdx wire atFileEnd
        read gd pos rel coords permit receipt ids r ok⟩
  · rintro ⟨unique,atEnd,rows,source,noChange,t,complete,exactReport⟩
    obtain ⟨wire,built,seen⟩ := the_computed_physical_depth_suffices_for_every_addressed_original_sibling_slice523
      table unique owner ownerSlot whereIdx rows source
    have phase :=
      (g09_retained_epoch_is_final_iff_at_file_end_with_no_novel_literal_sibling_write523 ..).mpr ⟨atEnd,noChange⟩
    have ok :=
      (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522
        read .stableFileEnd gd pos rel coords permit receipt ids r).mpr ⟨t,complete,exactReport⟩
    simpa only [checkG09WithPhysicalSiblingTable523,built,checkG09AfterOriginalSiblingPass523,seen,phase] using ok

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
