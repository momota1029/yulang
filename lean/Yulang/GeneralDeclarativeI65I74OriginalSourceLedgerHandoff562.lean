import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerProducer562

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open Producer479 (TypedInput PriorPhase CompletedAssociation)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open InputCoordinates475 (rawAt)

/-- The later signed lane has its own typed geometry. This relation
allows an already recorded authored input to supply only its prior,
at exactly the same head, physical row and uses. -/
def OriginalAuthoredHandoff562 {p : FullProblem} {stage : OriginalFiniteSourceStage561 p}
    (event : AuthoredInputEvent561 p stage.authors)
    {n : Nat} {pos : Positions n} {rel : List (Fin n × Fin n)}
    (later : TypedInput p event.gd pos rel) : Prop :=
  (match later.backing with | .source _ => True | .released .. => False) ∧
  later.head = event.head ∧ later.declarationOrdinal = event.declarationOrdinal ∧
  later.rawOrdinal = event.first.raw ∧ later.rootRow = event.first.row ∧
  later.uses = event.uses ∧
  (∀ row, later.support.derivesFrom row .source ↔
    ∃ a ∈ stage.authors, a.row = row)

/-- A completed association is used only when the later typed channel
really names the same stage-native grant and the same old coordinates. -/
def OriginalReleasedHandoff562 {p : FullProblem} {stage : OriginalFiniteSourceStage561 p}
    (event : ReleasedInputEvent561 p stage.outputs stage.completionMarks)
    {n : Nat} {gd : CheckedTable p.old.state.core.current} {pos : Positions n}
    {rel : List (Fin n × Fin n)} (later : TypedInput p gd pos rel) : Prop :=
  match later.backing with
  | .source _ => False
  | .released owner phase write origin _ _ _ =>
    phase = event.phase ∧
      (⟨owner,later.rawOrdinal,later.rootRow,write,origin⟩ : CompletedAssociation) = event.association

theorem authored_source_event_provides_the_exact_prior_for_the_same_typed_input562
    {p : FullProblem} {stage : OriginalFiniteSourceStage561 p}
    {event : AuthoredInputEvent561 p stage.authors} (recorded : event ∈ stage.authoredReads)
    {n : Nat} {pos : Positions n} {rel : List (Fin n × Fin n)}
    {later : TypedInput p event.gd pos rel} (same : OriginalAuthoredHandoff562 event later) :
    ∃ prior : PriorPhase, StagePrior561 stage (originalStageLedger562 stage) prior ∧
      prior.recordedReads = some (InputReadPairs561 event.offered) ∧ prior.ExactFor later := by
  obtain ⟨prior,projection,order,_,replayed,first,_,read⟩ :=
    (original_stage_retains_each_independent_authored_or_released_event562 stage).1 event recorded
  obtain ⟨kind,head,_,raw,_,uses,origins⟩ := same
  refine ⟨prior,projection,order,?_⟩
  cases backing : later.backing with
  | released =>
    simp only [backing] at kind
  | source =>
    unfold PriorPhase.ExactFor
    rw [backing]
    refine ⟨?_,?_,?_,?_⟩
    · rw [projection.1]
      exact (originalStageLedger562 stage).tableAttached
    · intro row
      rw [projection.1]
      exact (List.mem_map (f := AuthoredEquationEvent561.row)).trans (origins row).symm
    · rw [head,uses]
      exact read
    · intro chosen eq
      have keep : InputReadPairs561 event.offered = chosen := Option.some.inj (order.symm.trans eq)
      rw [← keep,head,uses]
      refine ⟨event.offered,replayed,⟨event.first,first,raw.symm⟩,event.read⟩

theorem released_source_event_provides_the_exact_prior_for_the_same_typed_input562
    {p : FullProblem} {stage : OriginalFiniteSourceStage561 p}
    {event : ReleasedInputEvent561 p stage.outputs stage.completionMarks}
    (recorded : event ∈ stage.releasedReads)
    {n : Nat} {gd : CheckedTable p.old.state.core.current} {pos : Positions n}
    {rel : List (Fin n × Fin n)} {later : TypedInput p gd pos rel}
    (same : OriginalReleasedHandoff562 event later) :
    ∃ prior : PriorPhase, StagePrior561 stage (originalStageLedger562 stage) prior ∧
      prior.recordedReads = none ∧ prior.ExactFor later := by
  obtain ⟨prior,projection,order,contains,_,_,_⟩ :=
    (original_stage_retains_each_independent_authored_or_released_event562 stage).2 event recorded
  refine ⟨prior,projection,order,?_⟩
  unfold OriginalReleasedHandoff562 at same
  unfold PriorPhase.ExactFor
  cases backing : later.backing with
  | source =>
    simp only [backing] at same
  | released =>
    rw [backing] at same
    change _ ∈ prior.completed
    simpa only [same.2] using contains

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
