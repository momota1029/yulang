import Yulang.GeneralDeclarativeI65I74G21StructuredValueSeedFrame543
import Yulang.GeneralDeclarativeI65I74G21UnionDistinctRoster541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open PresenceNormalForm (Atom)

def queryStructuredUnion543 (s : State) (a b : RowTerm Nat) : Option Bool :=
  (compileStructuredUnionFrame543 s).map
    (fun data => checkDistinctFiniteUnionSliceEntailment541 data.1 a b)

theorem structured_union_query_is_exact_in_all_actual_original_models543
    {s : State} {cs} {kept : List (Atom Nat)} {seed : Model}
    (comp : compileStructuredUnionFrame543 s = some (cs,kept))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed) (a b : RowTerm Nat) :
    queryStructuredUnion543 s a b = some true ↔
    ∀ m, Fits s m → Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) := by
  simp only [queryStructuredUnion543,comp,Option.map_some,Option.some.injEq,
    deduplicated_union_checker_returns_the_same_boolean541,
    finite_union_checker_is_exact_under_all_real_assignments_of_the_pure_slice541]
  constructor
  · intro yes m fits
    exact yes m.assignment (every_original_fit_yields_the_exact_structured_seed_and_row_slice543
      comp fits).2
  · intro yes m fit
    let rebuilt := restoreFullUnionFrameModel542 s seed m
    have eval (r : RowTerm Nat) : writtenRowInModel542 rebuilt r =
        r.eval CommonNominalFullCarrier.model m :=
      evaluating_written_unions_uses_only_the_row_components542 rebuilt.assignment m (fun _ => rfl) r
    rw [← eval a,← eval b]
    exact yes rebuilt (every_structured_row_solution_rebuilds_one_original_fit_with_its_retained_values543
      comp seedOk fit)

def materializeStructuredUnionCounterfit543 (s : State) (seed : Model) (a b : RowTerm Nat) : Option Model := do
  let data ← compileStructuredUnionFrame543 s
  let flags ← explainFailedFiniteUnionQuery541 data.1 a b
  pure (restoreFullUnionFrameModel542 s seed (authoredFlagProbe541 flags))

theorem materialized_structured_row_witness_is_a_genuine_original_counterfit543
    {s : State} {cs} {kept : List (Atom Nat)} {seed out : Model} {a b : RowTerm Nat}
    (comp : compileStructuredUnionFrame543 s = some (cs,kept))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (made : materializeStructuredUnionCounterfit543 s seed a b = some out) :
    Fits s out ∧ ¬ Common.rowLe (writtenRowInModel542 out a) (writtenRowInModel542 out b) ∧
      (∀ n, (out.assignment n).1 = (seed.assignment n).1) ∧ out.nativeSyntax = seed.nativeSyntax := by
  unfold materializeStructuredUnionCounterfit543 at made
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
  refine ⟨every_structured_row_solution_rebuilds_one_original_fit_with_its_retained_values543
    comp seedOk fits,?_,fun n => rfl,rfl⟩
  rw [eval a,eval b]
  exact no

theorem every_false_structured_row_query_materializes_a_model543
    {s : State} {cs} {kept : List (Atom Nat)} {seed : Model} {a b : RowTerm Nat}
    (comp : compileStructuredUnionFrame543 s = some (cs,kept))
    (no : queryStructuredUnion543 s a b = some false) :
    ∃ out, materializeStructuredUnionCounterfit543 s seed a b = some out := by
  have flagFalse : checkFiniteUnionSliceEntailment541 cs a b = false := by
    simpa [queryStructuredUnion543,comp,deduplicated_union_checker_returns_the_same_boolean541] using no
  obtain ⟨flags,good⟩ := explain_failed_finite_union_query_returns_a_witness541 cs a b flagFalse
  exact ⟨restoreFullUnionFrameModel542 s seed (authoredFlagProbe541 flags),
    by simp [materializeStructuredUnionCounterfit543,comp,good]⟩

theorem unsupported_structured_inputs_have_no_row_sign543
    {s : State} (unsupported : compileStructuredUnionFrame543 s = none) (a b : RowTerm Nat) :
    queryStructuredUnion543 s a b = none := by simp [queryStructuredUnion543,unsupported]

end Yulang.G21OriginalKind535
