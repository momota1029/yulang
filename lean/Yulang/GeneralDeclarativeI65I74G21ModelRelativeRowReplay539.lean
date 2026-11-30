import Yulang.GeneralDeclarativeI65I74G21ActualModelDependentRowFixture539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleRegularGraph (Graph successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open FiniteWorklist (Path)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Yulang.QuotientObservation471 (Wire replay ReturnsUpToEquality exists_exact_finite_replay)

def ReturnsInInterpretedRows539 (table : RowAwareTable539 n) (colors : Nat → Nat)
    (rows : RowAssignment539) (root : Fin n) : Prop :=
  ∃ first ∈ successors (rowAwareGraph539 table colors) root, ∃ last,
    Path (successors (rowAwareGraph539 table colors)) first last ∧
      InterpretedVertexSame539 table rows last root

theorem when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
    {table : RowAwareTable539 n} {colors : Nat → Nat} {rows : RowAssignment539}
    (kinds : RowAwareKinds539 table) (fidelity : ExactModelRowColors539 table rows colors) (i : Fin n) :
    ReturnsUpToEquality (rowAwareGraph539 table colors) i ↔
      ReturnsInInterpretedRows539 table colors rows i := by
  constructor
  · rintro ⟨a,edge,last,walk,eq⟩
    exact ⟨a,edge,last,walk,(graph_equality_with_exact_model_row_colors_matches_the_actual_interpreted_regular_carrier539
      kinds fidelity last i).mp eq⟩
  · rintro ⟨a,edge,last,walk,eq⟩
    exact ⟨a,edge,last,walk,(graph_equality_with_exact_model_row_colors_matches_the_actual_interpreted_regular_carrier539
      kinds fidelity last i).mpr eq⟩

theorem successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539
    (table : RowAwareTable539 n) (f g : Nat → Nat) (i : Fin n) :
    successors (rowAwareGraph539 table f) i = successors (rowAwareGraph539 table g) i := by
  cases label : (table i).label <;> simp [successors,rowAwareGraph539,label]

theorem independently_correct_row_color_names_cannot_change_any_model_relative_return539
    {table : RowAwareTable539 n} {f g : Nat → Nat} {rows : RowAssignment539}
    (kinds : RowAwareKinds539 table) (one : ExactModelRowColors539 table rows f)
    (another : ExactModelRowColors539 table rows g) (i : Fin n) :
    ReturnsUpToEquality (rowAwareGraph539 table f) i ↔ ReturnsUpToEquality (rowAwareGraph539 table g) i := by
  have relation : (successors (rowAwareGraph539 table f)) = (successors (rowAwareGraph539 table g)) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 table f g)
  have eq : ReturnsInInterpretedRows539 table f rows i ↔ ReturnsInInterpretedRows539 table g rows i := by
    simp [ReturnsInInterpretedRows539,relation]
  exact (when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539 kinds one i).trans
    (eq.trans (when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539 kinds another i).symm)

def replayRowAwareTable539 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wire : Fin n → RowAwareNodeWire539 p n) (colors : Nat → Nat) (i : Fin n)
    {k : Nat} (certificate : Wire n k) : Option Bool :=
  if checkRowAwareTable539 s pos table wire then replay (rowAwareGraph539 table colors) i certificate
  else none

theorem row_aware_source_replay_resolves_both_signs_under_independently_exact_colors539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wire : Fin n → RowAwareNodeWire539 p n}
    {colors : Nat → Nat} {rows : RowAssignment539}
    (source : checkRowAwareTable539 s pos table wire = true)
    (fidelity : ExactModelRowColors539 table rows colors) (i : Fin n) :
    ((∃ (k : Nat) (certificate : Wire n k),
       replayRowAwareTable539 s pos table wire colors i certificate = some true) ↔
      ReturnsInInterpretedRows539 table colors rows i) ∧
    ((∃ (k : Nat) (certificate : Wire n k),
       replayRowAwareTable539 s pos table wire colors i certificate = some false) ↔
      ¬ ReturnsInInterpretedRows539 table colors rows i) := by
  have closed : ∀ j, rowAwareGraph539 table colors j ≠ .unresolved := by
    intro j
    cases label : (table j).label <;> simp [rowAwareGraph539,label]
  have old := exists_exact_finite_replay closed i
  have facts := when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
    (authentic_row_aware_topology_preserves_every_child_kind539 source) fidelity i
  simpa [replayRowAwareTable539,source] using And.intro (old.1.trans facts) (old.2.trans (not_congr facts))

end Yulang.G21OriginalKind535
