import Yulang.GeneralDeclarativeI65I74G21PureRowSliceSemantics539

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)

def stateWithOriginalRows539 (rows : List (Atom Nat)) : State :=
  replaceOrdinary536 recursiveState537
    {recursiveState537.current.ordinary with normal := ⟨rows,[]⟩}

def sameFixtureValueWithRows539 (rows : RowAssignment539) : Model :=
  {actualCyclicModel537 with assignment := fun name => ((actualCyclicModel537.assignment name).1,rows name)}

def PureAuthoredAtoms539 (rows : List (Atom Nat)) : Prop :=
  ∀ atom ∈ rows, ∃ a b : RowPoint539, atom = .rowLe a.term b.term

theorem arbitrary_unary_row_fits_extend_to_the_actual_mixed_source_value_witness539
    {rows : List (Atom Nat)} {m : RowAssignment539}
    (pure : PureAuthoredAtoms539 rows) (rowFit : FitsUnaryRowSlice539 rows m) :
    Fits (stateWithOriginalRows539 rows) (sameFixtureValueWithRows539 m) := by
  have previous := mixed_recursive_source_state_has_an_actual_regular_fitted_model537
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro atom know
    change atom ∈ rows at know
    obtain ⟨a,b,rfl⟩ := pure atom know
    obtain ⟨index,found⟩ := List.getElem?_of_mem know
    have actual := rowFit index a b found
    cases a <;> cases b <;> exact actual
  · intro _ impossible; cases impossible
  · intro equation member
    exact previous.1.1.2 equation member
  · intro _ impossible; cases impossible
  · exact previous.2

theorem actual_mixed_fixture_all_model_row_inclusion_is_exact_in_the_unary_slice539
    {rows : List (Atom Nat)} (pure : PureAuthoredAtoms539 rows) (a b : RowPoint539) :
    (∀ m, Fits (stateWithOriginalRows539 rows) m → Common.rowLe (a.eval m) (b.eval m)) ↔
      sealedRowEntails539 rows a b := by
  have isolated := every_unary_row_slice_inclusion_is_exactly_reachability_or_forced_empty539 rows a b
  constructor
  · intro all
    apply isolated.mp
    intro model fit
    have accepted := all _ (arbitrary_unary_row_fits_extend_to_the_actual_mixed_source_value_witness539 pure fit)
    cases a <;> cases b <;> exact accepted
  · intro facts m fit
    have accepted := isolated.mpr facts _ (every_old_fit_projects_to_the_original_unary_row_slice539 fit)
    cases a <;> cases b <;> exact accepted

theorem actual_mixed_fixture_all_model_row_equality_is_exactly_the_two_directed_entailments539
    {rows : List (Atom Nat)} (pure : PureAuthoredAtoms539 rows) (a b : RowPoint539) :
    (∀ m, Fits (stateWithOriginalRows539 rows) m → a.eval m = b.eval m) ↔
      sealedRowEntails539 rows a b ∧ sealedRowEntails539 rows b a := by
  constructor
  · intro together
    refine ⟨(actual_mixed_fixture_all_model_row_inclusion_is_exact_in_the_unary_slice539 pure a b).mp ?_,
      (actual_mixed_fixture_all_model_row_inclusion_is_exact_in_the_unary_slice539 pure b a).mp ?_⟩
    · intro m fit; rw [together m fit]; exact Common.rowLe_refl _
    · intro m fit; rw [together m fit]; exact Common.rowLe_refl _
  · rintro ⟨forward,backward⟩ m fit
    exact Common.rowLe_antisymm
      ((actual_mixed_fixture_all_model_row_inclusion_is_exact_in_the_unary_slice539 pure a b).mpr forward m fit)
      ((actual_mixed_fixture_all_model_row_inclusion_is_exact_in_the_unary_slice539 pure b a).mpr backward m fit)

end Yulang.G21OriginalKind535.Actual.Cyclic537
