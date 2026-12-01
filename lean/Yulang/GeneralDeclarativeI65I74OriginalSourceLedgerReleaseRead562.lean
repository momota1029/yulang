import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerAvailability562

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessNativeValue360 (Write)
open NativeProducer465 (CheckedPhase PhaseOriginAt checkPhaseOrigin finite_phase_origin_check_iff_literal_placed_active_row)

/-- The next stage has its own requested recorded exact coordinates
and current phase. Reading a release needs all three independent legs:
the original native placement, a completed original issuer on this
tape, and a present phase grant for this exact write and original route. -/
def readOriginalStageRelease562 {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (which : Fin stage.outputs.length) (phase : CheckedPhase p.old.state.core)
    (write : Write) (ordinal : Nat) :
    Option (ReleasedInputEvent561 p stage.outputs stage.completionMarks) :=
  if placed : stage.outputs[which].placement.nativeRef = some (write,ordinal) then
    if completed : stage.completionMarks.any
        (fun mark => decide (mark.issuerMark = stage.outputs[which].issuerMark)) = true then
      if granted : checkPhaseOrigin phase write stage.outputs[which].row.left ordinal = true then
        some ⟨which,write,ordinal,placed,
          by simpa only [List.any_eq_true,decide_eq_true_eq] using completed,
          phase,(finite_phase_origin_check_iff_literal_placed_active_row ..).mp granted⟩
      else none
    else none
  else none

theorem exact_original_release_event_is_read_at_its_own_stage_coordinates562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (event : ReleasedInputEvent561 p stage.outputs stage.completionMarks) :
    readOriginalStageRelease562 stage event.which event.phase event.write event.originOrdinal =
      some event := by
  cases event with
  | mk which write ordinal placed completed phase granted =>
    have completedBit : stage.completionMarks.any
        (fun mark => decide (mark.issuerMark = stage.outputs[which].issuerMark)) = true := by
      simpa only [List.any_eq_true,decide_eq_true_eq] using completed
    have grantedBit := (finite_phase_origin_check_iff_literal_placed_active_row ..).mpr granted
    simp only [readOriginalStageRelease562,placed,completedBit,grantedBit,dite_true]

theorem a_stage_release_read_retains_all_supplied_physical_coordinates562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) (which : Fin stage.outputs.length)
    (phase : CheckedPhase p.old.state.core) (write : Write) (ordinal : Nat)
    {event : ReleasedInputEvent561 p stage.outputs stage.completionMarks}
    (read : readOriginalStageRelease562 stage which phase write ordinal = some event) :
    event.which = which ∧ event.phase = phase ∧ event.write = write ∧
      event.originOrdinal = ordinal := by
  unfold readOriginalStageRelease562 at read
  split at read
  · split at read
    · split at read
      · cases read; exact ⟨rfl,rfl,rfl,rfl⟩
      · cases read
    · cases read
  · cases read

/-- The executable reader constructs a release event from the three
lower-level facts; neither a release event nor a diagnostic is a premise. -/
theorem stage_release_is_some_iff_original_placement_completion_and_current_grant562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) (which : Fin stage.outputs.length)
    (phase : CheckedPhase p.old.state.core) (write : Write) (ordinal : Nat) :
    (readOriginalStageRelease562 stage which phase write ordinal).isSome = true ↔
      stage.outputs[which].placement.nativeRef = some (write,ordinal) ∧
      (∃ mark ∈ stage.completionMarks, mark.issuerMark = stage.outputs[which].issuerMark) ∧
      PhaseOriginAt phase write stage.outputs[which].row.left ordinal := by
  constructor
  · intro read
    cases found : readOriginalStageRelease562 stage which phase write ordinal with
    | none => simp [found] at read
    | some event =>
      obtain ⟨i,h,w,o⟩ :=
        a_stage_release_read_retains_all_supplied_physical_coordinates562 stage which phase write ordinal found
      subst which
      subst phase
      subst write
      subst ordinal
      exact ⟨event.original,event.grantedIssuer,event.released⟩
  · rintro ⟨original,marked,granted⟩
    let event : ReleasedInputEvent561 p stage.outputs stage.completionMarks :=
      ⟨which,write,ordinal,original,marked,phase,granted⟩
    have ran : readOriginalStageRelease562 stage which phase write ordinal = some event :=
      exact_original_release_event_is_read_at_its_own_stage_coordinates562 stage event
    simp only [ran,Option.isSome_some]

/-- A genuine grant cannot populate an absent or different completion
log; refusing this read leaves the source stage unmodified. -/
theorem missing_same_issuer_completion_blocks_the_stage_release_reader562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) (which : Fin stage.outputs.length)
    (phase : CheckedPhase p.old.state.core) (write : Write) (ordinal : Nat)
    (none : ∀ mark ∈ stage.completionMarks, mark.issuerMark ≠ stage.outputs[which].issuerMark) :
    readOriginalStageRelease562 stage which phase write ordinal = .none := by
  have notCompleted : ¬ stage.completionMarks.any
        (fun mark => decide (mark.issuerMark = stage.outputs[which].issuerMark)) = true := by
    intro yes
    obtain ⟨mark,member,same⟩ := by
      simpa only [List.any_eq_true,decide_eq_true_eq] using yes
    exact none mark member same
  unfold readOriginalStageRelease562
  split <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
