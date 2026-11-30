import Yulang.GeneralDeclarativeI65I74G21MixedVisibleSeedFrame544
import Yulang.GeneralDeclarativeI65I74G21UnionDistinctRoster541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open PresenceNormalForm (Atom)

def queryMixedVisibleUnion544 (s : State) (a b : RowTerm Nat) : Option Bool :=
  (compileMixedVisibleUnionFrame544 s).map
    (fun data => checkDistinctFiniteUnionSliceEntailment541 data.1 a b)

theorem mixed_visible_union_query_is_exact_in_all_actual_original_models544
    {s : State} {cs} {kept : List (Atom Nat)} {vis : VisibleValuePairs544} {seed : Model}
    (comp : compileMixedVisibleUnionFrame544 s = some (cs,kept,vis))
    (seedOk : MixedVisibleSeed544 s kept vis seed) (a b : RowTerm Nat) :
    queryMixedVisibleUnion544 s a b = some true ↔
    ∀ m, Fits s m → Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) := by
  simp only [queryMixedVisibleUnion544,comp,Option.map_some,Option.some.injEq,
    deduplicated_union_checker_returns_the_same_boolean541,
    finite_union_checker_is_exact_under_all_real_assignments_of_the_pure_slice541]
  constructor
  · intro yes m fits
    exact yes m.assignment (every_original_fit_yields_a_seed_with_real_visible_equations_and_the_exact_row_slice544
      comp fits).2
  · intro yes m fit
    let rebuilt := restoreFullUnionFrameModel542 s seed m
    have eval (r : RowTerm Nat) : writtenRowInModel542 rebuilt r =
        r.eval CommonNominalFullCarrier.model m :=
      evaluating_written_unions_uses_only_the_row_components542 rebuilt.assignment m (fun _ => rfl) r
    rw [← eval a,← eval b]
    exact yes rebuilt (every_mixed_visible_row_solution_rebuilds_an_original_fit_from_both_retained_value_conditions544
      comp seedOk fit)

def materializeMixedVisibleUnionCounterfit544 (s : State) (seed : Model) (a b : RowTerm Nat) : Option Model := do
  let data ← compileMixedVisibleUnionFrame544 s
  let flags ← explainFailedFiniteUnionQuery541 data.1 a b
  pure (restoreFullUnionFrameModel542 s seed (authoredFlagProbe541 flags))

theorem materialized_mixed_visible_row_witness_is_a_genuine_original_counterfit544
    {s : State} {cs} {kept : List (Atom Nat)} {vis : VisibleValuePairs544} {seed out : Model} {a b : RowTerm Nat}
    (comp : compileMixedVisibleUnionFrame544 s = some (cs,kept,vis))
    (seedOk : MixedVisibleSeed544 s kept vis seed)
    (made : materializeMixedVisibleUnionCounterfit544 s seed a b = some out) :
    Fits s out ∧ ¬ Common.rowLe (writtenRowInModel542 out a) (writtenRowInModel542 out b) ∧
      (∀ n, (out.assignment n).1 = (seed.assignment n).1) ∧ out.nativeSyntax = seed.nativeSyntax := by
  unfold materializeMixedVisibleUnionCounterfit544 at made
  rw [comp] at made
  have step : ((explainFailedFiniteUnionQuery541 cs a b).map
      (fun flags => restoreFullUnionFrameModel542 s seed (authoredFlagProbe541 flags))) = some out := by
    cases answer : explainFailedFiniteUnionQuery541 cs a b with
    | none => simp [answer] at made
    | some bits => simpa [answer] using made
  obtain ⟨flags,got,rfl⟩ := Option.map_eq_some_iff.mp step
  obtain ⟨fits,no⟩ := computed_failed_finite_union_query_gives_actual_countermodel541 cs a b flags got
  let actual := restoreFullUnionFrameModel542 s seed (authoredFlagProbe541 flags)
  have eval (r : RowTerm Nat) : writtenRowInModel542 actual r =
      r.eval CommonNominalFullCarrier.model (authoredFlagProbe541 flags) :=
    evaluating_written_unions_uses_only_the_row_components542 actual.assignment
      (authoredFlagProbe541 flags) (fun _ => rfl) r
  refine ⟨every_mixed_visible_row_solution_rebuilds_an_original_fit_from_both_retained_value_conditions544
    comp seedOk fits,?_,fun n => rfl,rfl⟩
  rw [eval a,eval b]
  exact no

theorem every_false_mixed_visible_row_query_materializes_a_model544
    {s : State} {cs} {kept : List (Atom Nat)} {vis : VisibleValuePairs544} {seed : Model} {a b : RowTerm Nat}
    (comp : compileMixedVisibleUnionFrame544 s = some (cs,kept,vis))
    (no : queryMixedVisibleUnion544 s a b = some false) :
    ∃ out, materializeMixedVisibleUnionCounterfit544 s seed a b = some out := by
  have flagFalse : checkFiniteUnionSliceEntailment541 cs a b = false := by
    simpa [queryMixedVisibleUnion544,comp,deduplicated_union_checker_returns_the_same_boolean541] using no
  obtain ⟨flags,good⟩ := explain_failed_finite_union_query_returns_a_witness541 cs a b flagFalse
  exact ⟨restoreFullUnionFrameModel542 s seed (authoredFlagProbe541 flags),
    by simp [materializeMixedVisibleUnionCounterfit544,comp,good]⟩

theorem unsupported_mixed_visible_inputs_have_no_row_sign544
    {s : State} (unsupported : compileMixedVisibleUnionFrame544 s = none) (a b : RowTerm Nat) :
    queryMixedVisibleUnion544 s a b = none := by simp [queryMixedVisibleUnion544,unsupported]

end Yulang.G21OriginalKind535
