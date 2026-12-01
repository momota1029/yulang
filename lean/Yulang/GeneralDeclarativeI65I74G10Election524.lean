import Yulang.GeneralDeclarativeI65I74G10MarkReflection524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (visible485 PreElection485)
open MergedAmbiguity522 (G09OriginalReader522)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def selectMarkedSeats524 {p : FullProblem} (marks : List MarkedSeat524) (gate : Option PreElection485) :
    Option Seat524 :=
  if checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand then none
  else if gate = some (.allSafe (marks.map (·.seat.raw))) ∧ marks.all (·.mark != .deferred) = true then
    match (marks.filter (·.mark == .matched)).map (·.seat) with
    | [selected] => some selected
    | _ => none
  else none

theorem select_marks_only_after_root_and_exact_ordered_gate524
    {p : FullProblem} (marks : List MarkedSeat524) (gate : Option PreElection485) (selected : Seat524) :
    selectMarkedSeats524 (p := p) marks gate = some selected ↔
      ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
      gate = some (.allSafe (marks.map (·.seat.raw))) ∧
      (∀ row ∈ marks, row.mark ≠ .deferred) ∧
      (marks.filter (·.mark == .matched)).map (·.seat) = [selected] := by
  have waits : marks.all (·.mark != .deferred) = true ↔
      ∀ row ∈ marks, row.mark ≠ .deferred := by simp [List.all_eq_true]
  have localList : ∀ xs : List Seat524,
      (match xs with | [item] => some item | _ => none) = some selected ↔ xs = [selected] := by
    intro xs
    cases xs with
    | nil => simp
    | cons item tail => cases tail <;> simp
  rw [← check_raw_demand_cycle_exact496]
  unfold selectMarkedSeats524
  split
  · next recursive => simp [recursive]
  · next nonrecursive =>
    constructor
    · intro ok
      split at ok
      · next h => exact ⟨nonrecursive,h.1,waits.mp h.2,(localList _).mp ok⟩
      · contradiction
    · rintro ⟨_,exactGate,noWait,chosen⟩
      rw [ite_eq_left ⟨exactGate,waits.mpr noWait⟩]
      exact (localList _).mpr chosen

def electOriginalSeat524 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) : Option Seat524 :=
  (readOriginalMarks524 read 0 (visible485 p)).bind fun marks => selectMarkedSeats524 (p := p) marks gate

theorem original_election_is_exactly_unique_matched_seat_of_complete_independent_list524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (selected : Seat524) :
    electOriginalSeat524 read gate = some selected ↔ ExactG10Winner524 read gate selected := by
  unfold electOriginalSeat524 ExactG10Winner524
  simp only [Option.bind_eq_some_iff, read_reflects_the_entire_independent_visible_and_raw_mark_list524,
    select_marks_only_after_root_and_exact_ordered_gate524]

/-- Conditional on the unchanged fixed source statement. The independent
judgment is a relation over typed reads, not a warrant for a total reader. -/
theorem fixed_G10_goal_for_complete_original_source_marks524 : G10Goal := by
  intro _ p s read
  exact ⟨checkOriginalMarks524 read, electOriginalSeat524 read,
    original_mark_checker_is_sound_and_complete524 read,
    original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 read⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
