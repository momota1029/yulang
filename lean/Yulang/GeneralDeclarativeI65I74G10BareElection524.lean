import Yulang.GeneralDeclarativeI65I74G10ActualBareReader524
import Yulang.GeneralDeclarativeI65I74G10SeatIntegrity524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (visible485)
open Opaque448 (NamedWire)
open Opaque448.Roster (VerifiedPoint readBarePoint)
open GeneralDeclarativePriority321 (RootRecurs)

theorem no_defer_can_be_synthesized_by_a_complete_bare_reader524
    {p : FullProblem} {s : SourceLedger502 p} (point : VerifiedPoint p.old)
    {i ds marks} (source : OriginalMarks524 (s := s) (readFromBarePoint524 point) i ds marks) :
    ∀ row ∈ marks, row.mark ≠ .deferred := by
  induction source with
  | nil => simp
  | cons seat got mark _ ih =>
    intro row here
    rcases List.mem_cons.mp here with h|h
    · subst row
      intro deferred
      exact bare_head_read_can_never_issue_a_defer_reason524 point seat ⟨_,got,deferred ▸ mark⟩
    · exact ih _ h

/-- A separate entry for opaque nullary nominal heads. The physical
point reader proves raw root safety; no ordinary signed route is
invented for a nullary nominal whose graph description is unavailable. -/
def electFromBarePoint524 {p : FullProblem} {s : SourceLedger502 p} (point : VerifiedPoint p.old) :
    Option Seat524 := do
  let marks ← readOriginalMarks524 (s := s) (readFromBarePoint524 point) 0 (visible485 p)
  selectMarkedSeats524 (p := p) marks (some (.allSafe (marks.map (·.seat.raw))))

def electBareSource524 {p : FullProblem} {s : SourceLedger502 p} (wire : NamedWire) : Option Seat524 :=
  (readBarePoint p.old wire).bind (electFromBarePoint524 (s := s))

theorem a_bare_source_elects_exactly_a_unique_matched_seat_without_inventing_a_signed_walk524
    {p : FullProblem} {s : SourceLedger502 p} (wire : NamedWire) (chosen : Seat524) :
    electBareSource524 (s := s) wire = some chosen ↔
      ∃ (point : VerifiedPoint p.old) (marks : List MarkedSeat524),
        readBarePoint p.old wire = some point ∧
        OriginalMarks524 (s := s) (readFromBarePoint524 point) 0 (visible485 p) marks ∧
        (marks.filter (·.mark == .matched)).map (·.seat) = [chosen] := by
  constructor
  · intro ran
    obtain ⟨v,known,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨marks,read,selected⟩ := Option.bind_eq_some_iff.mp rest
    have h := (read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mp read
    have one := ((select_marks_only_after_root_and_exact_ordered_gate524 ..).mp selected).2.2.2
    exact ⟨v,marks,known,h,one⟩
  · rintro ⟨v,marks,known,h,one⟩
    have safe : ¬RootRecurs p.old.state.core.current.ordinary p.old.root.demand := v.safe
    apply Option.bind_eq_some_iff.mpr
    refine ⟨v,known,?_⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨marks,(read_reflects_the_entire_independent_visible_and_raw_mark_list524 ..).mpr h,?_⟩
    exact (select_marks_only_after_root_and_exact_ordered_gate524 ..).mpr
      ⟨safe,rfl,no_defer_can_be_synthesized_by_a_complete_bare_reader524 v h,one⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
