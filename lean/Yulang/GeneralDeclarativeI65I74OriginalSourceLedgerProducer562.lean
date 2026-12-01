import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerGoal561
import Yulang.GeneralDeclarativeI65I74GuardedSupplyWitness507
import Yulang.GeneralDeclarativeCompoundEndpoints338

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached origin support visible_iff)
open GeneralDeclarativeInlineTrace331 (Read Args Fields)
open GeneralDeclarativeCompoundEndpoints338 (closed_mono)
open GeneralDeclarativeLowerKnown321 (alias_mono)
open InputCoordinates475 (FirstIs PairedOldRows478 StampedRead rawAt
  ordered_old_stamp_recovery_has_independent_exact_replay478)
open Producer479 (PriorPhase)
open CandidateTape485 (OriginalRosterCell485)
open G06Scope498

/-- View the original finite tape without choosing new occurrences or
changing a saved index. Pending output rows are retained but not released. -/
def originalStageTable562 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) : Table :=
  ⟨AuthoredRows561 stage.authors,stage.outputs.map (fun o => (o.row,o.owner)),
    stage.completionMarks.map (·.issuerMark.owner)⟩

def original_stage_table_attached562 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) :
    Attached (rawAt p) (originalStageTable562 stage) where
  authored := by
    intro row member
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_of_getElem? a.placed
  produced := by
    intro pair member
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_of_getElem? e.atRaw

/-- Source support is exactly the provenance of the original tape; the
ordinary raw snapshot remains the same, including invisible rows. -/
def originalStageLedger562 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) :
    SourceLedger502 p :=
  let table := originalStageTable562 stage
  let att := original_stage_table_attached562 stage
  { done := (· ∈ table.released)
    backed := support att
    table := table
    frames := stage.whereLocations.filterMap (fun loc => readG06OriginalLocation498 p loc.1 loc.2)
    tableAttached := ⟨att⟩
    released := fun _ _ => Iff.rfl
    visible := fun row => (visible_iff att row).symm }

theorem original_stage_slots_and_origins_are_exact562 {p : FullProblem}
    (stage : OriginalFiniteSourceStage561 p) :
    StageCorrespondence561 stage (originalStageLedger562 stage) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,rfl⟩
  · intro owner
    change owner ∈ stage.completionMarks.map (·.issuerMark.owner) ↔ _
    exact List.mem_map
  · intro row
    change row ∈ stage.authors.map (·.row) ↔ _
    exact List.mem_map
  · intro row owner
    change (row,owner) ∈ stage.outputs.map (fun o => (o.row,o.owner)) ↔ _
    simp only [List.mem_map,Prod.mk.injEq]

/-- Enlarging only the same authorized equation list preserves the
same positive read, including the written marks of a closed record. -/
theorem inline_read_keeps_exact_marks_on_more_authorized_rows562
    {s t : GeneralDeclarativeHead320.State} (norm : s.normal = t.normal)
    (more : s.equations ⊆ t.equations) (read : Read s mode x y uses) :
    Read t mode x y uses := by
  refine Read.rec
    (motive_1 := fun a b c d _ => Read t a b c d)
    (motive_2 := fun a b c d _ => Args t a b c d)
    (motive_3 := fun a b c d _ => Fields t a b c d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ read
  · intros; exact .capture
  · intro _ _ _ _ _ _ notName alias row _ ih
    exact .expose notName (alias_mono norm more alias) (more row) ih
  · intro _ _ _ _ _ _ ih
    exact .primitive ih
  · intro _ _ _ _ _ _ ih
    exact Read.nominal ih
  · intro _ _ _ _ _ _ ih
    exact .variant ih
  · intro _ _ _ _ _ _ _ _ _ first last
    exact .join first last
  · intro _ _ _ _ _ _ _ _ _ _ seen unique nonempty sorted _ tailCode _ h1 h2
    exact .record (closed_mono norm more seen) unique nonempty sorted h1 tailCode h2
  · intros; exact .nil
  · intro _ _ _ _ _ _ _ _ _ first last
    exact .cons first last
  · intros; exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ first last
    exact .cons first last

theorem authored_offer_recovers_both_original_positions562 {p : FullProblem}
    {authors : List (AuthoredEquationEvent561 p)} (offered : List StampedRead)
    (exactOffer : ∀ point ∈ offered,
      ∃ a, authors[point.author]? = some a ∧ a.rawOrdinal = point.raw ∧ a.row = point.row) :
    PairedOldRows478 (rawAt p).equations (AuthoredRows561 authors) (InputReadPairs561 offered) offered := by
  induction offered with
  | nil => exact .nil
  | cons point rest ih =>
    obtain ⟨a,byAuthor,byRaw,same⟩ := exactOffer point List.mem_cons_self
    have placed : (rawAt p).equations[point.raw]? = some point.row := by
      rw [← byRaw,← same]
      exact a.placed
    have author : (AuthoredRows561 authors)[point.author]? = some point.row := by
      simp [AuthoredRows561,List.getElem?_map,byAuthor,same]
    exact .cons rfl placed author (ih fun v hv => exactOffer v (List.mem_cons_of_mem _ hv))

def originalStagePrior562 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (recorded : Option (List InputCoordinates475.SourceIndexPair478)) : PriorPhase :=
  ⟨originalStageTable562 stage,stage.releasedReads.map ReleasedInputEvent561.association,recorded⟩

theorem original_stage_retains_each_independent_authored_or_released_event562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) :
    StageInputEventsRetained561 stage (originalStageLedger562 stage) := by
  constructor
  · intro event _member
    let prior := originalStagePrior562 stage (some (InputReadPairs561 event.offered))
    have paired := authored_offer_recovers_both_original_positions562 event.offered event.exactOffer
    refine ⟨prior,⟨rfl,rfl⟩,rfl,paired,ordered_old_stamp_recovery_has_independent_exact_replay478.mpr paired,
      event.chosen,?_,?_⟩
    · obtain ⟨_,before,after,seq,_⟩ := event.chosen
      have firstIn : event.first ∈ event.offered := by rw [seq]; simp
      obtain ⟨a,h,_,e⟩ := event.exactOffer event.first firstIn
      exact ((original_stage_slots_and_origins_are_exact562 stage).2.2.2.2.1 _).mpr
        ⟨a,List.mem_of_getElem? h,e⟩
    · refine inline_read_keeps_exact_marks_on_more_authorized_rows562
        (s := ⟨(rawAt p).normal,event.offered.map StampedRead.row⟩)
        (t := ⟨(rawAt p).normal,prior.authors.authored⟩) rfl ?_ event.read
      intro row hr
      obtain ⟨pt,was,rfl⟩ := List.mem_map.mp hr
      obtain ⟨a,h,_,eq⟩ := event.exactOffer pt was
      exact List.mem_map.mpr ⟨a,List.mem_of_getElem? h,eq⟩
  · intro event member
    let prior := originalStagePrior562 stage none
    refine ⟨prior,⟨rfl,rfl⟩,rfl,List.mem_map.mpr ⟨event,member,rfl⟩,?_,?_,event.released⟩
    · have hh : stage.outputs[event.which] ∈ stage.outputs := List.getElem_mem ..
      exact ((original_stage_slots_and_origins_are_exact562 stage).2.2.2.2.2.1 _ _).mpr
        ⟨stage.outputs[event.which],hh,rfl,rfl⟩
    · obtain ⟨mark,there,same⟩ := event.grantedIssuer
      exact ((original_stage_slots_and_origins_are_exact562 stage).2.2.2.1 _).mpr
        ⟨mark,there,congrArg OriginalIssuer561.owner same⟩

/-- The frozen C561 proposition holds without a supplied ledger, prior
or finished consumer report. Original finite stage retention is still
the stated scope; no old front-end completeness is inferred. -/
theorem fixed_original_source_ledger_producer_holds562 :
    OriginalSourceLedgerProducerGoal561 := by
  intro p request original stage
  let s := originalStageLedger562 stage
  obtain ⟨authority,certificate,models⟩ :=
    fixed_guarded_source_supply_holds_on_independent_original_stages507 p request original s
  refine ⟨s,original_stage_slots_and_origins_are_exact562 stage,
    original_stage_retains_each_independent_authored_or_released_event562 stage,
    authority,certificate,models,?_⟩
  intro key token yes
  exact ((checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s key token).mp yes).1.2

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
