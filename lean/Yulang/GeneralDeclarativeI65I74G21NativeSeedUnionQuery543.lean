import Yulang.GeneralDeclarativeI65I74G21NativeSeedFullUnion543
import Yulang.GeneralDeclarativeI65I74G21UnionDistinctRoster541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)

def queryNativeUnion543 (s : State) (a b : RowTerm Nat) : Option Bool :=
  (compileNativeSeedUnionFrame543 s).map (fun cs => checkDistinctFiniteUnionSliceEntailment541 cs a b)

theorem verified_native_union_query_is_exact_in_all_original_fits543
    {s : State} {cs : List UnionRowConstraint541}
    (comp : compileNativeSeedUnionFrame543 s = some cs) (nonempty : ∃ seed, Fits (nativeSeedFrame543 s) seed)
    (a b : RowTerm Nat) :
    queryNativeUnion543 s a b = some true ↔
    ∀ m, Fits s m → Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) := by
  simp only [queryNativeUnion543,comp,Option.map_some,Option.some.injEq,
    deduplicated_union_checker_returns_the_same_boolean541,
    finite_union_checker_is_exact_under_all_real_assignments_of_the_pure_slice541]
  constructor
  · intro all m fit
    exact all m.assignment (every_original_full_fit_satisfies_the_proved_tautology_aware_union_compilation543 comp fit)
  · rintro all assignment allowed
    obtain ⟨seed,old⟩ := nonempty
    let restored := restoreFullUnionFrameModel542 s seed assignment
    have rowEval (r : RowTerm Nat) : writtenRowInModel542 restored r =
        r.eval CommonNominalFullCarrier.model assignment :=
      evaluating_written_unions_uses_only_the_row_components542 restored.assignment assignment (fun _ => rfl) r
    rw [← rowEval a, ← rowEval b]
    exact all restored (a_structural_native_seed_and_fitting_rows_construct_a_genuine_original_full_fit543 comp old allowed)

theorem verified_native_union_failure_reconstructs_a_genuine_original_counterfit543
    {s : State} {a b : RowTerm Nat} {seed : Model} (oldFit : Fits (nativeSeedFrame543 s) seed)
    (no : queryNativeUnion543 s a b = some false) :
    ∃ m, Fits s m ∧ ¬ Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) ∧
      (∀ n, (m.assignment n).1 = (seed.assignment n).1) ∧ m.nativeSyntax = seed.nativeSyntax := by
  obtain ⟨cs,comp,notTrue⟩ := Option.map_eq_some_iff.mp no
  have test : checkFiniteUnionSliceEntailment541 cs a b = false := by
    rw [← deduplicated_union_checker_returns_the_same_boolean541]
    exact notTrue
  obtain ⟨bits,answer⟩ := explain_failed_finite_union_query_returns_a_witness541 cs a b test
  obtain ⟨valid,fails⟩ := computed_failed_finite_union_query_gives_actual_countermodel541 cs a b bits answer
  let rows := authoredFlagProbe541 bits
  let restored := restoreFullUnionFrameModel542 s seed rows
  have perm (r : RowTerm Nat) : writtenRowInModel542 restored r = r.eval CommonNominalFullCarrier.model rows :=
    evaluating_written_unions_uses_only_the_row_components542 restored.assignment rows (fun _ => rfl) r
  refine ⟨restored,a_structural_native_seed_and_fitting_rows_construct_a_genuine_original_full_fit543 comp oldFit valid,
    ?_,fun n => rfl,rfl⟩
  rw [perm a,perm b]
  exact fails

theorem unsupported_native_union_input_has_no_entailment_answer543
    {s : State} (unknown : compileNativeSeedUnionFrame543 s = none) (a b : RowTerm Nat) :
    queryNativeUnion543 s a b = none := by simp [queryNativeUnion543,unknown]

theorem verified_native_union_query_is_false_iff_a_genuine_original_fit_refutes_it543
    {s : State} {cs : List UnionRowConstraint541} {seed : Model}
    (comp : compileNativeSeedUnionFrame543 s = some cs) (old : Fits (nativeSeedFrame543 s) seed) (a b : RowTerm Nat) :
    queryNativeUnion543 s a b = some false ↔
    ∃ m, Fits s m ∧ ¬ Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) := by
  constructor
  · intro bad
    obtain ⟨m,fit,no,_,_⟩ := verified_native_union_failure_reconstructs_a_genuine_original_counterfit543 old bad
    exact ⟨m,fit,no⟩
  · rintro ⟨m,fit,notLe⟩
    cases bit : checkDistinctFiniteUnionSliceEntailment541 cs a b with
    | false => simp [queryNativeUnion543,comp,bit]
    | true =>
      have yes : queryNativeUnion543 s a b = some true := by simp [queryNativeUnion543,comp,bit]
      exact False.elim (notLe ((verified_native_union_query_is_exact_in_all_original_fits543
        comp ⟨seed,old⟩ a b).mp yes m fit))

end Yulang.G21OriginalKind535
