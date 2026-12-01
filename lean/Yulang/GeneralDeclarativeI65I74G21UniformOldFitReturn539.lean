import Yulang.GeneralDeclarativeI65I74G21UniversalTypedRowEquality539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open FiniteWorklist (Path)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality replay exists_exact_finite_replay)

def commonRowGraph539 (s : State) (table : RowAwareTable539 n) :=
  rowAwareGraph539 table (computedUniversalRowColors539 (normalAtoms537 s) table)

def SameActualWalkForEveryFit539 (s : State) (table : RowAwareTable539 n) (root : Fin n) : Prop :=
  let next := successors (commonRowGraph539 s table)
  ∃ child ∈ next root, ∃ last, Path next child last ∧
    ∀ m : Model, Fits s m → InterpretedVertexSame539 table (RowsOfOldModel539 m) last root

def SomeActualWalkForEachFit539 (s : State) (table : RowAwareTable539 n) (root : Fin n) : Prop :=
  ∀ m : Model, Fits s m →
    ReturnsInInterpretedRows539 table (computedUniversalRowColors539 (normalAtoms537 s) table) (RowsOfOldModel539 m) root

theorem all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539
    {s : State} {table : RowAwareTable539 n} (kinds : RowAwareKinds539 table) (lift : RealizesUnarySeparator539 s)
    (root : Fin n) :
    ReturnsUpToEquality (commonRowGraph539 s table) root ↔ SameActualWalkForEveryFit539 s table root := by
  constructor
  · rintro ⟨child,edge,last,walk,obs⟩
    exact ⟨child,edge,last,walk,(one_full_model_realizing_the_unary_separator_makes_the_all_fit_interpretation_exact539
      kinds lift last root).mp obs⟩
  · rintro ⟨child,edge,last,walk,agree⟩
    exact ⟨child,edge,last,walk,(one_full_model_realizing_the_unary_separator_makes_the_all_fit_interpretation_exact539
      kinds lift last root).mpr agree⟩

theorem the_same_actual_walk_is_sufficient_and_necessary_when_every_old_fit_has_some_walk539
    {s : State} {table : RowAwareTable539 n} (kinds : RowAwareKinds539 table) (lift : RealizesUnarySeparator539 s)
    (root : Fin n) :
    SameActualWalkForEveryFit539 s table root ↔ SomeActualWalkForEachFit539 s table root := by
  constructor
  · rintro ⟨child,edge,last,walk,loc⟩ m fit
    exact ⟨child,edge,last,walk,loc m fit⟩
  · intro all
    obtain ⟨m,fit,solution⟩ := lift
    have existsHere := all m fit
    rw [solution] at existsHere
    have exactColors := computed_universal_row_classes_are_exact_in_the_separating_assignment539 (normalAtoms537 s) table
    have returns := (when_the_model_row_colors_are_exact_the_quotient_return_is_semantic_for_that_model539
        kinds exactColors root).mpr existsHere
    exact (all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539 kinds ⟨m,fit,solution⟩ root).mp returns

def replayUniversalRowTable539 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n) {k : Nat}
    (cert : Wire n k) : Option Bool :=
  if checkAllUnary539 (normalAtoms537 s) then
    replayRowAwareTable539 s pos table wires (computedUniversalRowColors539 (normalAtoms537 s) table) root cert
  else none

theorem a_guarded_universal_row_table_replays_both_signs_for_all_source_models539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires : Fin n → RowAwareNodeWire539 p n}
    (topology : checkRowAwareTable539 s pos table wires = true)
    (pure : EntireUnaryAtoms539 (normalAtoms537 s)) (lift : RealizesUnarySeparator539 s) (root : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replayUniversalRowTable539 s pos table wires root w = some true) ↔
      SameActualWalkForEveryFit539 s table root) ∧
    ((∃ (k : Nat) (w : Wire n k), replayUniversalRowTable539 s pos table wires root w = some false) ↔
      ¬ SameActualWalkForEveryFit539 s table root) := by
  have yes := (unary_guard_accepts_exactly_complete_input_shape539 _).mpr pure
  have closed : ∀ i, commonRowGraph539 s table i ≠ .unresolved := by
    intro i
    cases found : (table i).label <;> simp [commonRowGraph539,rowAwareGraph539,found]
  have work := exists_exact_finite_replay closed root
  have meaning := all_fit_quotient_return_exactly_means_one_actual_walk_for_all_old_fits539
    (authentic_row_aware_topology_preserves_every_child_kind539 topology) lift root
  simpa [replayUniversalRowTable539,replayRowAwareTable539,commonRowGraph539,yes,topology] using
    And.intro (work.1.trans meaning) (work.2.trans (not_congr meaning))

theorem missing_supported_unary_scope_produces_no_universal_row_sign539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires : Fin n → RowAwareNodeWire539 p n}
    (no : ¬ EntireUnaryAtoms539 (normalAtoms537 s)) (root : Fin n) {k : Nat} (cert : Wire n k) :
    replayUniversalRowTable539 s pos table wires root cert = none := by
  have guard' : checkAllUnary539 (normalAtoms537 s) = false := by
    cases yes : checkAllUnary539 (normalAtoms537 s)
    · rfl
    · exact False.elim (no ((unary_guard_accepts_exactly_complete_input_shape539 _).mp yes))
  simp [replayUniversalRowTable539,guard']

end Yulang.G21OriginalKind535
