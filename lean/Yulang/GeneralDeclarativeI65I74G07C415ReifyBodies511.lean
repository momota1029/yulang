import Yulang.GeneralDeclarativeI65I74G07C415ReplaysOriginal511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed ClosedRows ClosedParent ClosedChild query415 readParent415 readChild415)
open List410 (ExactEscapeWire checkExactEscape)
open OpenTail414 (checkRawSiteCycle496 checkRawDemandCycle496)

theorem discovered_parent_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
    {s q} {a : ClosedRows s q} (v : ClosedParent a)
    (found : discoverClosedParent511 a = some v)
    (w : ExactEscapeWire) (valid : checkExactEscape s.core.current.ordinary a.intSlot w = true) :
    ∃ j, readParent415 a j w = some v := by
  unfold discoverClosedParent511 at found
  obtain ⟨c,pick,body⟩ := Option.bind_eq_some_iff.mp found
  unfold singleVisibleOriginalCandidate511 at pick
  obtain ⟨j,_,readJ⟩ := Option.bind_eq_some_iff.mp pick
  refine ⟨j,?_⟩
  unfold readParent415
  simp only [readJ,Bind.bind,Option.bind,dite_eq_left valid]
  dsimp only at body
  by_cases raw : checkRawSiteCycle496 s.core.current.ordinary a.intSlot = false
  · rw [dite_eq_left raw] at body
    exact body
  · rw [dite_eq_right raw] at body
    contradiction

theorem discovered_child_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
    {s q} {a : ClosedRows s q} {p : ClosedParent a} (v : ClosedChild p)
    (found : discoverClosedChild511 p = some v)
    (w : ExactEscapeWire) (valid : checkExactEscape s.core.current.ordinary a.strSlot w = true) :
    ∃ j, readChild415 p j w = some v := by
  unfold discoverClosedChild511 at found
  obtain ⟨c,pick,body⟩ := Option.bind_eq_some_iff.mp found
  unfold singleVisibleOriginalCandidate511 at pick
  obtain ⟨j,_,readJ⟩ := Option.bind_eq_some_iff.mp pick
  refine ⟨j,?_⟩
  unfold readChild415
  simp only [readJ,Bind.bind,Option.bind,dite_eq_left valid]
  dsimp only at body
  by_cases raw : checkRawSiteCycle496 s.core.current.ordinary a.strSlot = false
  · rw [dite_eq_left raw] at body
    exact body
  · rw [dite_eq_right raw] at body
    contradiction

theorem discovered_closed_selection_contains_exact_reader_steps511
    {p : Problem} {v : VerifiedClosed p} (found : discoverOldClosedSelection511 p = some v) :
    discoverClosedRows511 p = some v.rows ∧
    discoverClosedParent511 v.rows = some v.parent ∧
    discoverClosedChild511 v.parent = some v.child := by
  unfold discoverOldClosedSelection511 at found
  dsimp only at found
  by_cases root : checkRawDemandCycle496 p.state.core.current.ordinary p.root.demand = false
  · rw [dite_eq_left root] at found
    obtain ⟨a,readRows,t⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨parent,readParent,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨child,readChild,t⟩ := Option.bind_eq_some_iff.mp t
    by_cases sub : checkRawDemandCycle496 p.state.core.current.ordinary
        (query415 p.root parent.childRole a.residual).demand = false
    · rw [dite_eq_left sub] at t
      cases Option.some.inj t
      exact ⟨readRows,readParent,readChild⟩
    · rw [dite_eq_right sub] at t
      contradiction
  · rw [dite_eq_right root] at found
    contradiction

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
