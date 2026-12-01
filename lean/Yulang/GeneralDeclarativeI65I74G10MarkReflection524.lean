import Yulang.GeneralDeclarativeI65I74G10Goal524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (visible485)
open MergedAmbiguity522

def markOfAssessment524 {p : FullProblem} {s : SourceLedger502 p} {i raw d} :
    Assessment522 s i raw d → Mark524
  | .originalMatch _ | .groupedMatch _ => .matched
  | .rigidMiss _ | .guardedMiss _ => .incompatible
  | .waiting _ => .deferred

theorem marks_reflect_positive_source_evidence524
    {p : FullProblem} {s : SourceLedger502 p} {i raw d}
    (a : Assessment522 s i raw d) (v : Mark524) :
    markOfAssessment524 a = v ↔ SourceMark524 a v := by
  constructor
  · rintro rfl
    cases a <;> constructor
  · intro ok
    cases ok <;> rfl

def sourceMarksOfTape524 {p : FullProblem} {s : SourceLedger502 p} {i ds} :
    G09Roster522 s i ds → List MarkedSeat524
  | .nil => []
  | @G09Roster522.cons _ _ i raw d _ _ a tail =>
    ⟨⟨i,raw,d.id⟩,markOfAssessment524 a⟩ :: sourceMarksOfTape524 tail

theorem complete_actual_tape_has_its_exact_original_marks524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    {i ds} (t : G09Roster522 s i ds) (h : EveryOriginalG09CellRead522 read t) :
    OriginalMarks524 read i ds (sourceMarksOfTape524 t) := by
  induction h with
  | nil => exact .nil
  | cons seen _ later =>
    exact .cons _ seen ((marks_reflect_positive_source_evidence524 ..).mp rfl) later

theorem every_independent_complete_mark_list_has_a_typed_tape524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    {i ds marks} (h : OriginalMarks524 read i ds marks) :
    ∃ t : G09Roster522 s i ds, EveryOriginalG09CellRead522 read t ∧ sourceMarksOfTape524 t = marks := by
  induction h with
  | nil => exact ⟨.nil,.nil,rfl⟩
  | cons seat seen correct _ ih =>
    obtain ⟨t,h,et⟩ := ih
    refine ⟨.cons seat _ t,.cons seen h,?_⟩
    simp only [sourceMarksOfTape524, (marks_reflect_positive_source_evidence524 ..).mpr correct, et]

def readOriginalMarks524 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (i : Nat) (ds : List GeneralDeclarations.Declaration) : Option (List MarkedSeat524) :=
  (readG09OriginalRoster522 read i ds).map sourceMarksOfTape524

theorem read_reflects_the_entire_independent_visible_and_raw_mark_list524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (i : Nat) (ds : List GeneralDeclarations.Declaration) (marks : List MarkedSeat524) :
    readOriginalMarks524 read i ds = some marks ↔ OriginalMarks524 read i ds marks := by
  constructor
  · intro got
    obtain ⟨t,ran,rfl⟩ := Option.map_eq_some_iff.mp got
    exact complete_actual_tape_has_its_exact_original_marks524 read t
      (an_accepted_original_g09_tape_used_each_actual_slot_without_filling_any_missing_assessment522 read t ran)
  · intro exact
    obtain ⟨t,all,rfl⟩ := every_independent_complete_mark_list_has_a_typed_tape524 read exact
    exact Option.map_eq_some_iff.mpr ⟨t,
      independently_read_original_assessments_replay_the_same_whole_candidate_list_in_order522 read t all,rfl⟩

def checkOriginalMarks524 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (marks : List MarkedSeat524) : Bool :=
  decide (readOriginalMarks524 read 0 (visible485 p) = some marks)

theorem original_mark_checker_is_sound_and_complete524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) (marks : List MarkedSeat524) :
    checkOriginalMarks524 read marks = true ↔ OriginalMarks524 read 0 (visible485 p) marks := by
  simpa only [checkOriginalMarks524,decide_eq_true_eq] using
    read_reflects_the_entire_independent_visible_and_raw_mark_list524 read 0 (visible485 p) marks

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
