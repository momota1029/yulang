import Yulang.GeneralDeclarativeI65I74G21AuthoredVisibleCore540
import Yulang.GeneralDeclarativeI65I74G21ConcreteNegativeRowReplay539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRoleRegularGraph (successors)
open Yulang.QuotientObservation471 (Wire)

def VisibleRowPoint540.toFactoredRowPoint : VisibleRowPoint540 → RowPoint539
  | .empty => .empty
  | .named n => .named n

theorem the_authored_operand_retains_its_same_unary_factored_term540 (p : VisibleRowPoint540) :
    p.toFactoredRowPoint.term = p.term := by
  cases p <;> rfl

theorem all_generated_authored_edges_are_unary_and_keep_the_old_atom_prefix540
    (s : State) (ps : AuthoredRowPairs540)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) :
    RowFactoredOriginal539 (appendAuthoredRowsToOrdinary540 s ps) := by
  refine ⟨?_,rfl⟩
  intro atom mem
  change atom ∈ normalAtoms537 s ++ emitAuthoredRows540 ps at mem
  obtain old|new := List.mem_append.mp mem
  · exact base atom old
  · obtain ⟨⟨x,y⟩,_,one⟩ := List.mem_flatMap.mp new
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one
    rcases one with rfl|rfl
    · exact ⟨x.toFactoredRowPoint,y.toFactoredRowPoint,by
        rw [the_authored_operand_retains_its_same_unary_factored_term540,
          the_authored_operand_retains_its_same_unary_factored_term540]⟩
    · exact ⟨y.toFactoredRowPoint,x.toFactoredRowPoint,by
        rw [the_authored_operand_retains_its_same_unary_factored_term540,
          the_authored_operand_retains_its_same_unary_factored_term540]⟩

theorem a_single_actual_return_for_every_fit_survives_exact_authored_compilation_both_ways540
    {s : State} {ps : AuthoredRowPairs540} (compile : compileAuthoredVisible540 s.current.visible = some ps)
    (table : RowAwareTable539 n) (root : Fin n) :
    SameActualWalkForEveryFit539 (appendAuthoredRowsToOrdinary540 s ps) table root ↔
      SameActualWalkForEveryFit539 s table root := by
  have next : successors (commonRowGraph539 (appendAuthoredRowsToOrdinary540 s ps) table) =
      successors (commonRowGraph539 s table) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table _ _)
  unfold SameActualWalkForEveryFit539
  rw [next]
  constructor
  · rintro ⟨child,edge,last,walk,all⟩
    exact ⟨child,edge,last,walk,fun m f =>
      all m (visible_compilation_preserves_assignment_and_native_origins_forward540 compile f)⟩
  · rintro ⟨child,edge,last,walk,all⟩
    refine ⟨child,edge,last,walk,fun m f => ?_⟩
    exact all (restoreOriginalAuthoredViews540 s m)
      (visible_compilation_constructs_the_original_authored_values_back_without_changing_rows540 compile f).1

def replayCompiledAuthoredRows540 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat} (cert : Wire n k) : Option Bool :=
  if checkRowAwareTable539 s pos table wires then do
    let pairs ← compileAuthoredVisible540 s.current.visible
    replayFactoredSourceRows539 (appendAuthoredRowsToOrdinary540 s pairs) pos table wires root cert
  else none

theorem actual_authored_source_replays_the_two_exact_uniform_return_signs_in_the_compiled_fragment540
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires} {pairs : AuthoredRowPairs540}
    (compile : compileAuthoredVisible540 s.current.visible = some pairs)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) (fit : ∃ m, Fits s m)
    (original : checkRowAwareTable539 s pos table wires = true)
    (compiled : checkRowAwareTable539 (appendAuthoredRowsToOrdinary540 s pairs) pos table wires = true)
    (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayCompiledAuthoredRows540 s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayCompiledAuthoredRows540 s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  have sound := exact_factored_source_check_replays_a_uniform_positive_or_real_negative_with_a_known_old_fit539
    (all_generated_authored_edges_are_unary_and_keep_the_old_atom_prefix540 s pairs base)
    ((an_old_fitting_model_exists_exactly_when_the_compiled_ordinary_source_has_one540 compile).mp fit)
    compiled root
  rw [a_single_actual_return_for_every_fit_survives_exact_authored_compilation_both_ways540 compile table root] at sound
  simpa [replayCompiledAuthoredRows540,original,compile] using sound

theorem unsupported_authored_syntax_or_an_unreadable_original_source_gives_no_sign540
    (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n)
    (unknown : compileAuthoredVisible540 s.current.visible = none ∨ checkRowAwareTable539 s pos table wires = false)
    {k : Nat} (cert : Wire n k) : replayCompiledAuthoredRows540 s pos table wires root cert = none := by
  rcases unknown with unsupported|unreadable
  · cases read : checkRowAwareTable539 s pos table wires <;> simp [replayCompiledAuthoredRows540,unsupported,read]
  · simp [replayCompiledAuthoredRows540,unreadable]


theorem existence_of_an_actual_interpreted_return_does_not_depend_on_numeric_row_colors540
    (table : RowAwareTable539 n) (a b : Nat → Nat) (rows : RowAssignment539) (root : Fin n) :
    ReturnsInInterpretedRows539 table a rows root ↔ ReturnsInInterpretedRows539 table b rows root := by
  have graph : successors (rowAwareGraph539 table a) = successors (rowAwareGraph539 table b) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table a b)
  unfold ReturnsInInterpretedRows539
  rw [graph]

def authoredSeparatingModel540 (s : State) (pairs : AuthoredRowPairs540) (before : Model) : Model :=
  restoreOriginalAuthoredViews540 s (separatorModelOnFactoredSource539
    (appendAuthoredRowsToOrdinary540 s pairs) before)

theorem a_negative_authored_replay_reconstructs_a_refuting_fit_of_the_original_source540
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires} {pairs : AuthoredRowPairs540}
    (compile : compileAuthoredVisible540 s.current.visible = some pairs)
    (base : EntireUnaryAtoms539 (normalAtoms537 s)) {before : Model} (fit : Fits s before)
    (original : checkRowAwareTable539 s pos table wires = true)
    (compiled : checkRowAwareTable539 (appendAuthoredRowsToOrdinary540 s pairs) pos table wires = true)
    (root : Fin n)
    (negative : ∃ (k : Nat) (w : Wire n k), replayCompiledAuthoredRows540 s pos table wires root w = some false) :
    Fits s (authoredSeparatingModel540 s pairs before) ∧
      ∀ colors, ¬ ReturnsInInterpretedRows539 table colors
        (RowsOfOldModel539 (authoredSeparatingModel540 s pairs before)) root := by
  have next : ∃ (k : Nat) (w : Wire n k),
      replayFactoredSourceRows539 (appendAuthoredRowsToOrdinary540 s pairs) pos table wires root w = some false := by
    simpa [replayCompiledAuthoredRows540,original,compile] using negative
  have witness := every_negatively_replayed_factored_source_has_an_explicit_refuting_old_model539
    compiled (all_generated_authored_edges_are_unary_and_keep_the_old_atom_prefix540 s pairs base)
    (visible_compilation_preserves_assignment_and_native_origins_forward540 compile fit) root next
  refine ⟨(visible_compilation_constructs_the_original_authored_values_back_without_changing_rows540
    compile witness.1).1,?_⟩
  intro colors returned
  apply witness.2
  exact (existence_of_an_actual_interpreted_return_does_not_depend_on_numeric_row_colors540
    table colors _ _ root).mp returned

theorem an_original_refuting_fit_suffices_for_a_negative_authored_certificate540
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires} {pairs : AuthoredRowPairs540}
    (compile : compileAuthoredVisible540 s.current.visible = some pairs)
    (base : EntireUnaryAtoms539 (normalAtoms537 s))
    (original : checkRowAwareTable539 s pos table wires = true)
    (compiled : checkRowAwareTable539 (appendAuthoredRowsToOrdinary540 s pairs) pos table wires = true)
    {m : Model} (fit : Fits s m) (root : Fin n) (colors : Nat → Nat)
    (refutes : ¬ ReturnsInInterpretedRows539 table colors (RowsOfOldModel539 m) root) :
    ∃ (k : Nat) (w : Wire n k), replayCompiledAuthoredRows540 s pos table wires root w = some false := by
  apply (actual_authored_source_replays_the_two_exact_uniform_return_signs_in_the_compiled_fragment540
    compile base ⟨m,fit⟩ original compiled root).2.mpr
  rintro ⟨child,edge,last,walk,all⟩
  apply refutes
  have color := (existence_of_an_actual_interpreted_return_does_not_depend_on_numeric_row_colors540
    table (computedUniversalRowColors539 (normalAtoms537 s) table) colors (RowsOfOldModel539 m) root)
  exact color.mp ⟨child,edge,last,walk,all m fit⟩

end Yulang.G21OriginalKind535
