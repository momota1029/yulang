import Yulang.GeneralDeclarativeI65I74G21ForcedAndUnforcedActualReturns539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)

def RowFactoredOriginal539 (s : State) : Prop :=
  EntireUnaryAtoms539 (normalAtoms537 s) ∧ s.current.visible = []

def checkRowFactoredOriginal539 (s : State) : Bool :=
  checkAllUnary539 (normalAtoms537 s) && s.current.visible.isEmpty

theorem row_factorization_guard_checks_the_actual_ordinary_and_authored_frames539
    (s : State) :
    checkRowFactoredOriginal539 s = true ↔ RowFactoredOriginal539 s := by
  simp [checkRowFactoredOriginal539,RowFactoredOriginal539,unary_guard_accepts_exactly_complete_input_shape539]

def overwriteOnlyModelRows539 (before : Model) (rows : RowAssignment539) : Model :=
  {before with assignment := fun name => ((before.assignment name).1,rows name)}

theorem any_pure_row_solution_replaces_the_rows_of_an_old_fit_in_the_checked_frame539
    {s : State} {before : Model} (frame : RowFactoredOriginal539 s) (fit : Fits s before)
    (rows : RowAssignment539) (allowed : FitsUnaryRowSlice539 (normalAtoms537 s) rows) :
    Fits s (overwriteOnlyModelRows539 before rows) := by
  refine ⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩
  · intro atom member
    obtain ⟨x,y,rfl⟩ := frame.1 atom member
    obtain ⟨atOrdinal,known⟩ := List.getElem?_of_mem member
    have yes := allowed atOrdinal x y known
    cases x <;> cases y <;> exact yes
  · intro row has
    rw [frame.2] at has
    cases has

theorem any_old_fit_supplies_the_full_row_separator_when_the_source_frame_factorizes539
    {s : State} (frame : RowFactoredOriginal539 s) (fit : ∃ model, Fits s model) :
    RealizesUnarySeparator539 s := by
  obtain ⟨before,old⟩ := fit
  let rows := universalSeparatingRows539 (normalAtoms537 s)
  exact ⟨overwriteOnlyModelRows539 before rows,
    any_pure_row_solution_replaces_the_rows_of_an_old_fit_in_the_checked_frame539 frame old rows
      (one_row_assignment_simultaneously_realizes_every_nonforced_origin539 (normalAtoms537 s)),rfl⟩

def replayFactoredSourceRows539 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat} (cert : Wire n k) : Option Bool :=
  if checkRowFactoredOriginal539 s then replayUniversalRowTable539 s pos table wires root cert
  else none

theorem exact_factored_source_check_replays_a_uniform_positive_or_real_negative_with_a_known_old_fit539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires}
    (frame : RowFactoredOriginal539 s) (fit : ∃ m, Fits s m)
    (provenance : checkRowAwareTable539 s pos table wires = true) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayFactoredSourceRows539 s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayFactoredSourceRows539 s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  have yes := (row_factorization_guard_checks_the_actual_ordinary_and_authored_frames539 s).mpr frame
  have core := a_guarded_universal_row_table_replays_both_signs_for_all_source_models539 provenance frame.1
    (any_old_fit_supplies_the_full_row_separator_when_the_source_frame_factorizes539 frame fit) root
  simpa [replayFactoredSourceRows539,yes] using core

theorem replay_factored_source_refuses_to_sign_if_an_authored_frame_could_constrain_row_choices539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires}
    (unknown : ¬ RowFactoredOriginal539 s) (root : Fin n) {k : Nat} (cert : Wire n k) :
    replayFactoredSourceRows539 s pos table wires root cert = none := by
  have no : checkRowFactoredOriginal539 s = false := by
    cases answer : checkRowFactoredOriginal539 s
    · rfl
    · exact False.elim (unknown ((row_factorization_guard_checks_the_actual_ordinary_and_authored_frames539 s).mp answer))
  simp [replayFactoredSourceRows539,no]

end Yulang.G21OriginalKind535
