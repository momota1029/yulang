import Yulang.GeneralDeclarativeI65I74G09ObservedSiblingEntry523
import Yulang.GeneralDeclarativeI65I74G07ReplayOriginalFrames509

set_option maxHeartbeats 51000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

/-- Build the finite physically ordered event table with the ordinary
C509 source atlas reader. A missing typed output cannot turn into
a shorter table or a no-write event. -/
def realizeG09PhysicalFrameTable523 {p : FullProblem} :
    List (PhysicalOriginalFrame509 p) → Option (List (PhysicalEvent509 p))
  | [] => some []
  | ⟨q,f⟩ :: rest => do
    let event ← realizeCheckedSelectedFrame509 f
    let table ← realizeG09PhysicalFrameTable523 rest
    pure (⟨q,event⟩ :: table)

theorem a_frame_table_is_realized_iff_all_its_actual_checked_frames_can_read_their_outputs523
    {p : FullProblem} (rows : List (PhysicalOriginalFrame509 p)) :
    (realizeG09PhysicalFrameTable523 rows).isSome = true ↔
      ∀ f ∈ rows, (realizeCheckedSelectedFrame509 f.2).isSome = true := by
  induction rows with
  | nil => simp [realizeG09PhysicalFrameTable523]
  | cons row rest ih =>
    obtain ⟨q,f⟩ := row
    simp only [List.forall_mem_cons]
    cases here : realizeCheckedSelectedFrame509 f <;>
      simp [realizeG09PhysicalFrameTable523,here,←ih]
    cases tail : realizeG09PhysicalFrameTable523 rest <;> rfl

theorem actual_frame_realization_keeps_each_whole_request_at_its_literal_index523
    {p : FullProblem} (rows : List (PhysicalOriginalFrame509 p))
    (table : List (PhysicalEvent509 p)) (built : realizeG09PhysicalFrameTable523 rows = some table) :
    table.map Sigma.fst = rows.map Sigma.fst ∧
      readOriginalEventTable509 table = readEventFromActualFrameTable509 rows := by
  induction rows generalizing table with
  | nil =>
    have ht : [] = table := Option.some.inj built
    subst table
    exact ⟨rfl,rfl⟩
  | cons row rest ih =>
    obtain ⟨q,f⟩ := row
    obtain ⟨cell,event,tail⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨decoded,success,eq⟩ := Option.bind_eq_some_iff.mp tail
    have shape : ⟨q,cell⟩ :: decoded = table := Option.some.inj eq
    subst table
    have agree := ih decoded success
    constructor
    · simp [agree.1]
    · funext focus i
      letI := requestEq509
      cases i with
      | zero =>
        by_cases same : q = focus
        · subst focus
          simp [readOriginalEventTable509,readEventFromActualFrameTable509,readPhysicalSelectedFrame509,event]
        · simp [readOriginalEventTable509,readEventFromActualFrameTable509,readPhysicalSelectedFrame509,same]
      | succ i =>
        have tailRead := congrFun (congrFun agree.2 focus) i
        simpa only [readOriginalEventTable509,readEventFromActualFrameTable509,readPhysicalSelectedFrame509,
          List.getElem?_cons_succ] using tailRead


open SourceSupport502 (SourceLedger502)
open WholeMerge517 (gateOpenRoster519)
open CandidateTape485 (visible485 CandidateVisitKey485 G05SignedReceipt489)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

/-- Finite source adapter with no preloaded sibling output events or
user-supplied sibling wire. The original selected *frames* and the
existing checked compiler atlas remain independent inputs. -/
def checkG09FromOriginalSiblingFrames523 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) : Bool :=
  match realizeG09PhysicalFrameTable523 frames with
  | none => false
  | some table => checkG09WithObservedSiblingTable523 table owner ownerSlot whereIdx atFileEnd
      read gd pos rel coords permit receipt ids r

theorem g09_from_authored_sibling_frames_is_exact_for_actual_b6_replay_and_the_source_verdict523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (frames : List (PhysicalOriginalFrame509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) :
    checkG09FromOriginalSiblingFrames523 frames owner ownerSlot whereIdx atFileEnd
      read gd pos rel coords permit receipt ids r = true ↔
    ∃ table, realizeG09PhysicalFrameTable523 frames = some table ∧
      checkG09TableObservations523 table = true ∧ atFileEnd = true ∧
      ∃ rows, OriginalG09SiblingRows523 (readEventFromActualFrameTable509 frames) owner ownerSlot whereIdx rows ∧
        PhysicalBatchAlreadyRetained523 p rows ∧
        ∃ t : G09Roster522 s 0 (visible485 p), EveryOriginalG09CellRead522 read t ∧
          ExactG09Ambiguity522 t .stableFileEnd (gateOpenRoster519 p gd pos rel coords permit receipt) ids r := by
  cases framesRun : realizeG09PhysicalFrameTable523 frames with
  | none => simp [checkG09FromOriginalSiblingFrames523,framesRun]
  | some used =>
    rw [checkG09FromOriginalSiblingFrames523,framesRun]
    rw [the_observed_sibling_g09_entry_is_exact_without_asking_for_all_event_proofs523]
    rw [(actual_frame_realization_keeps_each_whole_request_at_its_literal_index523 frames used framesRun).2]
    simp

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
