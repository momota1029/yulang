import Yulang.GeneralDeclarativeI65I74G10MarkReflection524
import Yulang.GeneralDeclarativeI65I74OpaqueRosterRead448

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (OriginalRosterCell485)
open MergedAmbiguity522 (Assessment522 G09OriginalReader522)
open Opaque448.Roster (BareRow VerifiedPoint readBarePoint readBareRow read_bare_row_exact448)
open Opaque448 (NamedWire)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (AuthoredCandidate RigidCandidateMiss)

def bareAssessment524 {p : FullProblem} {s : SourceLedger502 p} {i raw d}
    (point : VerifiedPoint p.old) (seat : OriginalRosterCell485 p i (raw,d))
    (candidate : BareRow p.old.state.core d) : Assessment522 s i raw d :=
  if same : candidate.key = point.known.key then
    .originalMatch (.legacy ⟨List.mem_of_getElem? seat.1,candidate.covered,
      candidate.checked.signature,candidate.headRead point.known same⟩)
  else .rigidMiss (candidate.mismatch point.known same)

/-- Only a real declaration with a checked bare head can be examined.
The comparison emits a typed miss with a positive native-origin reason,
not merely a Boolean saying the old body selection failed. -/
def readFromBarePoint524 {p : FullProblem} {s : SourceLedger502 p}
    (point : VerifiedPoint p.old) : G09OriginalReader522 s :=
  fun _ _ d seat => (readBareRow p.old.state.core d).map (bareAssessment524 point seat)

def readG10Bare524 {p : FullProblem} {s : SourceLedger502 p} (wire : NamedWire) :
    G09OriginalReader522 s :=
  fun i raw d seat => (readBarePoint p.old wire).bind fun point => readFromBarePoint524 point i raw d seat

/-- Independent local criterion on the exact original, nullary nominal
name. It deliberately has no constructor for an unread or nonbare row. -/
inductive ExactBareMark524 {p : FullProblem} {d : Declaration}
    (point : VerifiedPoint p.old) : Mark524 → Prop where
  | same (candidate : BareRow p.old.state.core d)
      (same : candidate.key = point.known.key) : ExactBareMark524 point .matched
  | different (candidate : BareRow p.old.state.core d)
      (different : candidate.key ≠ point.known.key) : ExactBareMark524 point .incompatible

theorem the_actual_bare_head_read_reflects_internal_same_or_different_names524
    {p : FullProblem} {s : SourceLedger502 p} {i raw d}
    (point : VerifiedPoint p.old) (seat : OriginalRosterCell485 p i (raw,d)) (mark : Mark524) :
    (∃ a : Assessment522 s i raw d, readFromBarePoint524 point i raw d seat = some a ∧
      SourceMark524 a mark) ↔ ExactBareMark524 (d := d) point mark := by
  constructor
  · rintro ⟨a,seen,marked⟩
    obtain ⟨row,_,rfl⟩ := Option.map_eq_some_iff.mp seen
    by_cases h : row.key = point.known.key
    · simp only [bareAssessment524,dite_eq_left h] at marked
      cases marked
      exact .same row h
    · simp only [bareAssessment524,dite_eq_right h] at marked
      cases marked
      exact .different row h
  · intro actual
    cases actual with
    | same row eq =>
      exact ⟨bareAssessment524 (s := s) point seat row,by simp [readFromBarePoint524,read_bare_row_exact448 row],
        by simp only [bareAssessment524,dite_eq_left eq]; constructor⟩
    | different row ne =>
      exact ⟨bareAssessment524 (s := s) point seat row,by simp [readFromBarePoint524,read_bare_row_exact448 row],
        by simp only [bareAssessment524,dite_eq_right ne]; constructor⟩

theorem bare_head_read_can_never_issue_a_defer_reason524
    {p : FullProblem} {s : SourceLedger502 p} {i raw d}
    (point : VerifiedPoint p.old) (seat : OriginalRosterCell485 p i (raw,d)) :
    ¬ ∃ a : Assessment522 s i raw d, readFromBarePoint524 point i raw d seat = some a ∧
      SourceMark524 a .deferred := by
  intro has
  cases (the_actual_bare_head_read_reflects_internal_same_or_different_names524 point seat .deferred).mp has

theorem bare_head_with_missing_origin_or_unread_shape_is_not_a_definitive_miss524
    {p : FullProblem} {s : SourceLedger502 p} {i raw d} (wire : NamedWire)
    (seat : OriginalRosterCell485 p i (raw,d))
    (missing : readBarePoint p.old wire = none ∨ readBareRow p.old.state.core d = none) :
    readG10Bare524 (s := s) wire i raw d seat = none := by
  rcases missing with h|h
  · simp [readG10Bare524,h]
  · simp [readG10Bare524,readFromBarePoint524,h]

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
