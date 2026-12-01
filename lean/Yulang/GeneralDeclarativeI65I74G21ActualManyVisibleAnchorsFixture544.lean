import Yulang.GeneralDeclarativeI65I74G21CertifiedVisibleUnionQuery544
import Yulang.GeneralDeclarativeI65I74G21ActualEnforcedAnchorFixture544

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

def visibleChainOriginalViews544 : List AuthoredNominal :=
  [⟨51,31,9,[.value (.var 42)]⟩,⟨51,31,9,[.value (.var 43)]⟩,
   ⟨52,31,9,[.value (.var 43)]⟩,⟨52,31,9,[.value closedValueArrowAnchor544]⟩,
   ⟨53,31,9,[.value (.var 42)]⟩,⟨53,31,9,[.value effectfulWrittenValueArrow544]⟩]

def visibleChainOriginalState544 : State :=
  {realOriginalEnforcedAnchorFrame544 with current :=
    {realOriginalEnforcedAnchorFrame544.current with visible := visibleChainOriginalViews544}}

def visibleChainCoords544 : List OriginalAnchorCoordinates544 := [⟨0,1,0⟩,⟨2,3,0⟩]

def visibleChainKernel544 : ExactOriginalVisibleCompiler544 :=
  manyOriginalAnchorCompiler544 visibleChainCoords544

def visibleChainValues544 : VisibleValuePairs544 :=
  [(.var 42,.var 43),(.var 43,closedValueArrowAnchor544)]

def visibleChainSeed544 : Model :=
  {realEnforcedArrowAnchorSeed544 with assignment := fun n =>
    (if n = 43 then (realEnforcedArrowAnchorSeed544.assignment 42).1 else
      (realEnforcedArrowAnchorSeed544.assignment n).1,(realEnforcedArrowAnchorSeed544.assignment n).2)}

theorem two_distinct_original_visible_anchors_are_needed_for_this_actual_recursive_chain544 :
    compileEnforcedAnchorUnionFrame544 visibleChainOriginalState544 0 1 0 = none ∧
    compileEnforcedAnchorUnionFrame544 visibleChainOriginalState544 2 3 0 = none ∧
    compileCertifiedVisibleFrame544 visibleChainKernel544 visibleChainOriginalState544 =
      some (actualEnforcedAnchorRows544,[actualRetainedSourceAtom543],visibleChainValues544) ∧
    compileCertifiedVisibleFrame544 (manyOriginalAnchorCompiler544 visibleChainCoords544.reverse)
      visibleChainOriginalState544 = none := ⟨rfl,rfl,rfl,rfl⟩

theorem the_actual_chain_seed_checks_both_of_its_unmodified_source_equalities544 :
    MixedVisibleSeed544 visibleChainOriginalState544 [actualRetainedSourceAtom543]
      visibleChainValues544 visibleChainSeed544 := by
  have prev := the_actual_recursive_native_seed_checks_the_read_value_anchor_and_the_independent_ordinary_constraint544
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,prev.1.2⟩,?_⟩
  · intro item h
    change item ∈ [actualRetainedSourceAtom543] at h
    obtain rfl := List.mem_singleton.mp h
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
    change p ∈ [(.var 42,.var 43),(.var 43,closedValueArrowAnchor544)] at mem
    rcases List.mem_cons.mp mem with rfl|hm
    · rfl
    · obtain rfl := List.mem_singleton.mp hm
      rfl

theorem the_certified_multi_anchor_query_keeps_a_real_original_counterfit_for_the_chain544 :
    queryCertifiedVisibleUnion544 visibleChainKernel544 visibleChainOriginalState544 (.var 13) .empty = some true ∧
    ∃ m, Fits visibleChainOriginalState544 m ∧
      (m.assignment 42).1 = (m.assignment 43).1 ∧
      m.nativeSyntax = visibleChainSeed544.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 19).2 (m.assignment 7).2 := by
  have checked := two_distinct_original_visible_anchors_are_needed_for_this_actual_recursive_chain544.2.2.1
  have failed : queryCertifiedVisibleUnion544 visibleChainKernel544 visibleChainOriginalState544
    (.var 19) (.var 7) = some false := by decide
  obtain ⟨m,constructed⟩ := every_false_certified_visible_row_query_materializes_a_model544
    visibleChainKernel544 (seed := visibleChainSeed544) checked failed
  obtain ⟨fit,no,_,nativeEq⟩ := materialized_certified_visible_row_witness_is_a_genuine_original_counterfit544
    visibleChainKernel544 checked the_actual_chain_seed_checks_both_of_its_unmodified_source_equalities544 constructed
  have eq : readOriginalValueAnchor544 visibleChainOriginalViews544 0 1 0 = some (42,.var 43) := rfl
  have e := every_original_fit_checks_its_read_visible_value_anchor544 (s := visibleChainOriginalState544) eq fit
  exact ⟨by decide,m,fit,e,nativeEq,no⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
