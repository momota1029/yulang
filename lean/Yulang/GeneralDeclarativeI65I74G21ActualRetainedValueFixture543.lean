import Yulang.GeneralDeclarativeI65I74G21RetainedValueUnionQuery543
import Yulang.GeneralDeclarativeI65I74G21RequiredAliasNativeSeedFixture543

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)
open Core.PresenceGeneration (RowTerm)

def actualRetainedSourceAtom543 : Atom Nat := .tyLe (.var 15) (.base .int)

def originalSourceWithRealRetainedAtom543 : State :=
  let base := sourceWithCheckedRequiredAlias543
  let spec := {base.current.ordinary.normal with ordinary := actualRetainedSourceAtom543 :: authoredNormalAtoms540 base}
  let ordinary := {base.current.ordinary with normal := spec}
  {base with current := {base.current with ordinary := ordinary}}

def actualRowEqualityClauses543 : List UnionRowConstraint541 :=
  let a : RowTerm Nat := .var 5
  let j : RowTerm Nat := .join (.var 5) (.var 13)
  unionPairInclusions542 [(a,a),(a,j),(j,a),(j,j)]

theorem actual_source_retains_its_value_check_and_compiles_only_the_written_row_constraints543 :
    compileRetainedValueUnionFrame543 originalSourceWithRealRetainedAtom543 =
      some (actualRowEqualityClauses543,[actualRetainedSourceAtom543]) := rfl

theorem actual_original_native_seed_checks_the_real_retained_value_atom543 :
    Fits (retainedValueSeedFrame543 originalSourceWithRealRetainedAtom543 [actualRetainedSourceAtom543])
      nativeOnlyAliasSeed543 := by
  have prev := actual_recursive_literal_fixture_checks_all_retained_native_seed_requirements543
  refine ⟨⟨⟨⟨?_,prev.1.1.1.2⟩,prev.1.1.2⟩,?_⟩,prev.2⟩
  · intro atom hm
    change atom ∈ [actualRetainedSourceAtom543] at hm
    obtain rfl := List.mem_singleton.mp hm
    change CommonNominalFullCarrier.Subtype (.base .int) (.base .int)
    exact CommonNominalFullCarrier.subtype_refl _
  · intro _ noneHere
    cases noneHere

theorem real_original_source_with_value_atom_refuses_erasure_but_has_exact_retention_queries543 :
    queryNativeUnion543 originalSourceWithRealRetainedAtom543 (.var 13) (.var 5) = none ∧
    queryRetainedValueUnion543 originalSourceWithRealRetainedAtom543 (.var 13) (.var 5) = some true ∧
    queryRetainedValueUnion543 originalSourceWithRealRetainedAtom543 (.var 5) (.var 13) = some false := by
  decide

theorem actual_source_counterfit_has_the_genuine_value_atom_and_original_native_syntax543 :
    ∃ m, materializeRetainedValueUnionCounterfit543 originalSourceWithRealRetainedAtom543 nativeOnlyAliasSeed543
          (.var 5) (.var 13) = some m ∧
      Fits originalSourceWithRealRetainedAtom543 m ∧
      (m.assignment 15).1 = .base .int ∧ m.nativeSyntax = nativeOnlyAliasSeed543.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 5).2 (m.assignment 13).2 := by
  obtain ⟨m,found⟩ := every_false_retained_value_row_query_materializes_a_model543
    (seed := nativeOnlyAliasSeed543) actual_source_retains_its_value_check_and_compiles_only_the_written_row_constraints543
    real_original_source_with_value_atom_refuses_erasure_but_has_exact_retention_queries543.2.2
  obtain ⟨fit,bad,vals,native⟩ := materialized_retained_value_row_witness_is_an_actual_counterfit543
    actual_source_retains_its_value_check_and_compiles_only_the_written_row_constraints543
    actual_original_native_seed_checks_the_real_retained_value_atom543 found
  exact ⟨m,found,fit,vals 15,native,bad⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
