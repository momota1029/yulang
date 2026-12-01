import Yulang.GeneralDeclarativeI65I74G21ReplayOriginalOnlyAuthored540

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire)

theorem an_original_fitting_model_without_a_return_gives_an_original_only_negative_certificate540
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires} {pairs : AuthoredRowPairs540}
    (compile : compileAuthoredVisible540 s.current.visible = some pairs)
    (base : EntireUnaryAtoms539 (normalAtoms537 s))
    (original : checkRowAwareTable539 s pos table wires = true)
    {m : Model} (fits : Fits s m) (root : Fin n) (colors : Nat → Nat)
    (no : ¬ ReturnsInInterpretedRows539 table colors (RowsOfOldModel539 m) root) :
    ∃ (k : Nat) (w : Wire n k), replayOriginalOnlyAuthoredRows540 s pos table wires root w = some false := by
  apply (the_original_provenance_check_alone_suffices_for_both_authored_replay_signs540
    compile base ⟨m,fits⟩ original root).2.mpr
  rintro ⟨child,edge,last,walk,allModels⟩
  apply no
  exact (existence_of_an_actual_interpreted_return_does_not_depend_on_numeric_row_colors540
    table (computedUniversalRowColors539 (normalAtoms537 s) table) colors (RowsOfOldModel539 m) root).mp
    ⟨child,edge,last,walk,allModels m fits⟩

theorem both_authored_signs_describe_every_original_old_fit_or_an_actual_counterfit540
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires} {pairs : AuthoredRowPairs540}
    (compile : compileAuthoredVisible540 s.current.visible = some pairs)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) (fit : ∃ m, Fits s m)
    (original : checkRowAwareTable539 s pos table wires = true)
    (root : Fin n) (colors : Nat → Nat) :
    ((∃ (k : Nat) (w : Wire n k), replayOriginalOnlyAuthoredRows540 s pos table wires root w = some true) ↔
      ∀ m, Fits s m → ReturnsInInterpretedRows539 table colors (RowsOfOldModel539 m) root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayOriginalOnlyAuthoredRows540 s pos table wires root w = some false) ↔
      ∃ m, Fits s m ∧ ¬ ReturnsInInterpretedRows539 table colors (RowsOfOldModel539 m) root) := by
  have general := the_original_provenance_check_alone_suffices_for_both_authored_replay_signs540
    compile base fit original root
  obtain ⟨before,hBefore⟩ := fit
  have refuting (negative : ∃ (k : Nat) (w : Wire n k),
      replayOriginalOnlyAuthoredRows540 s pos table wires root w = some false) :
      ∃ m, Fits s m ∧ ¬ ReturnsInInterpretedRows539 table colors (RowsOfOldModel539 m) root := by
    have witness := original_only_authored_negative_replay_builds_a_refuting_fit_without_a_transformed_reader540
      compile base hBefore original root negative
    exact ⟨authoredSeparatingModel540 s pairs before,witness.1,witness.2 colors⟩
  refine ⟨⟨?_,?_⟩,⟨refuting,?_⟩⟩
  · intro yes m hm
    obtain ⟨child,edge,last,walk,all⟩ := general.1.mp yes
    exact (existence_of_an_actual_interpreted_return_does_not_depend_on_numeric_row_colors540
      table (computedUniversalRowColors539 (normalAtoms537 s) table) colors (RowsOfOldModel539 m) root).mp
      ⟨child,edge,last,walk,all m hm⟩
  · intro all
    apply general.1.mpr
    classical
    by_cases uniform : SameActualWalkForEveryFit539 s table root
    · exact uniform
    · obtain ⟨m,hm,negative⟩ := refuting (general.2.mpr uniform)
      exact False.elim (negative (all m hm))
  · rintro ⟨m,hm,no⟩
    exact an_original_fitting_model_without_a_return_gives_an_original_only_negative_certificate540
      compile base original hm root colors no

end Yulang.G21OriginalKind535
