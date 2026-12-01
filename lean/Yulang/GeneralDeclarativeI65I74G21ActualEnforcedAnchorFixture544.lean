import Yulang.GeneralDeclarativeI65I74G21EnforcedAnchorUnionQuery544
import Yulang.GeneralDeclarativeI65I74G21ActualFirstVisibleAnchorFixture544

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open CommonNominalFullCarrier (Ty)

def closedValueArrowAnchor544 : TyTerm Nat :=
  .arrow (.base .int) .empty (.base .int) .empty

def effectfulWrittenValueArrow544 : TyTerm Nat :=
  .arrow (.base .int) (.join (.var 5) (.var 13)) (.base .int) (.var 7)

def realOriginalEnforcedAnchors544 : List AuthoredNominal :=
  [⟨51,31,9,[.value (.var 42)]⟩,⟨51,31,9,[.value closedValueArrowAnchor544]⟩,
   ⟨52,31,9,[.value (.var 42)]⟩,⟨52,31,9,[.value effectfulWrittenValueArrow544]⟩]

def realOriginalEnforcedAnchorFrame544 : State :=
  {originalSourceWithRealRetainedAtom543 with current :=
    {originalSourceWithRealRetainedAtom543.current with visible := realOriginalEnforcedAnchors544}}

def actualEnforcedAnchorRows544 : List UnionRowConstraint541 :=
  unionPairInclusions542 [(.empty,.join (.var 5) (.var 13)),(.empty,.var 7)]

def actualEnforcedAnchorValues544 : VisibleValuePairs544 :=
  [(.var 42,closedValueArrowAnchor544)]

def realEnforcedArrowAnchorSeed544 : Model :=
  {nativeOnlyAliasSeed543 with assignment := fun n =>
    (if n = 42 then closedValueArrowAnchor544.eval CommonNominalFullCarrier.model nativeOnlyAliasSeed543.assignment
      else (nativeOnlyAliasSeed543.assignment n).1,(nativeOnlyAliasSeed543.assignment n).2)}

theorem existing_original_same_place_anchor_enables_an_unsupported_value_against_a_row_dependent_arrow544 :
    compileFirstAnchorUnionFrame544 realOriginalEnforcedAnchorFrame544 = none ∧
    readOriginalValueAnchor544 realOriginalEnforcedAnchors544 0 1 0 = some (42,closedValueArrowAnchor544) ∧
    compileEnforcedAnchorUnionFrame544 realOriginalEnforcedAnchorFrame544 0 1 0 =
      some (actualEnforcedAnchorRows544,[actualRetainedSourceAtom543],actualEnforcedAnchorValues544) :=
  ⟨rfl,rfl,rfl⟩

theorem the_actual_recursive_native_seed_checks_the_read_value_anchor_and_the_independent_ordinary_constraint544 :
    MixedVisibleSeed544 realOriginalEnforcedAnchorFrame544 [actualRetainedSourceAtom543]
      actualEnforcedAnchorValues544 realEnforcedArrowAnchorSeed544 := by
  have prev := actual_original_native_seed_checks_the_real_retained_value_atom543
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,prev.2⟩,?_⟩
  · intro item h
    change item ∈ [actualRetainedSourceAtom543] at h
    obtain rfl := List.mem_singleton.mp h
    change CommonNominalFullCarrier.Subtype (.base .int) (.base .int)
    exact CommonNominalFullCarrier.subtype_refl _
  · intro _ h
    cases h
  · intro eq h
    change eq ∈ [sameNumberRaw537,secondRawNominal537,rawLeaf] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro _ impossible
    cases impossible
  · intro p mem
    change p ∈ [(.var 42,closedValueArrowAnchor544)] at mem
    obtain rfl := List.mem_singleton.mp mem
    rfl

theorem the_read_original_arrow_anchor_forces_actual_empty_rows_but_does_not_extend_to_an_unrelated_row544 :
    queryEnforcedAnchorUnion544 realOriginalEnforcedAnchorFrame544 0 1 0 (.var 13) .empty = some true ∧
    queryEnforcedAnchorUnion544 realOriginalEnforcedAnchorFrame544 0 1 0 (.var 7) .empty = some true ∧
    queryEnforcedAnchorUnion544 realOriginalEnforcedAnchorFrame544 0 1 0 (.var 19) (.var 7) = some false := by decide

theorem an_enforced_anchor_counterfit_reconstructs_both_original_views_and_keeps_real_native_values544 :
    ∃ m, Fits realOriginalEnforcedAnchorFrame544 m ∧
      m.nativeSyntax = realEnforcedArrowAnchorSeed544.nativeSyntax ∧
      sameActualAuthoredValue544 (.var 42) closedValueArrowAnchor544 m.assignment ∧
      ¬ Common.rowLe (m.assignment 19).2 (m.assignment 7).2 := by
  have check := existing_original_same_place_anchor_enables_an_unsupported_value_against_a_row_dependent_arrow544.2.2
  have read := existing_original_same_place_anchor_enables_an_unsupported_value_against_a_row_dependent_arrow544.2.1
  obtain ⟨m,made⟩ := every_false_enforced_anchor_row_query_materializes_a_model544
    (seed := realEnforcedArrowAnchorSeed544) check
    the_read_original_arrow_anchor_forces_actual_empty_rows_but_does_not_extend_to_an_unrelated_row544.2.2
  obtain ⟨fits,failed,_,nativeEq⟩ := materialized_enforced_anchor_row_witness_is_a_genuine_original_counterfit544
    check the_actual_recursive_native_seed_checks_the_read_value_anchor_and_the_independent_ordinary_constraint544 made
  exact ⟨m,fits,nativeEq,every_original_fit_checks_its_read_visible_value_anchor544 read fits,failed⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
