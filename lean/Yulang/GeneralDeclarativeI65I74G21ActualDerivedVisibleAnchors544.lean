import Yulang.GeneralDeclarativeI65I74G21DeriveOriginalVisibleAnchors544
import Yulang.GeneralDeclarativeI65I74G21ActualManyVisibleAnchorsFixture544

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (Fits)

theorem the_actual_recursive_source_discovers_both_anchor_coordinates_without_external_indices544 :
    deriveOriginalVisibleAnchorCoordinates544 visibleChainOriginalViews544 = visibleChainCoords544 := rfl

theorem the_discovered_source_anchors_keep_the_original_obligations_and_both_query_signs544 :
    compileCertifiedVisibleFrame544 deriveOriginalVisibleCompiler544 visibleChainOriginalState544 =
      some (actualEnforcedAnchorRows544,[actualRetainedSourceAtom543],visibleChainValues544) ∧
    queryCertifiedVisibleUnion544 deriveOriginalVisibleCompiler544 visibleChainOriginalState544 (.var 13) .empty = some true ∧
    queryCertifiedVisibleUnion544 deriveOriginalVisibleCompiler544 visibleChainOriginalState544 (.var 19) (.var 7) = some false :=
  ⟨rfl,by decide,by decide⟩

theorem automatic_discovery_on_the_original_chain_still_produces_a_genuine_fitting_countermodel544 :
    ∃ m, materializeCertifiedVisibleUnionCounterfit544 deriveOriginalVisibleCompiler544 visibleChainOriginalState544
      visibleChainSeed544 (.var 19) (.var 7) = some m ∧ Fits visibleChainOriginalState544 m ∧
      m.nativeSyntax = visibleChainSeed544.nativeSyntax ∧
      ¬ Common.rowLe (m.assignment 19).2 (m.assignment 7).2 := by
  have read := the_discovered_source_anchors_keep_the_original_obligations_and_both_query_signs544.1
  obtain ⟨m,made⟩ := every_false_certified_visible_row_query_materializes_a_model544
    deriveOriginalVisibleCompiler544 (seed := visibleChainSeed544) read
    the_discovered_source_anchors_keep_the_original_obligations_and_both_query_signs544.2.2
  obtain ⟨fit,no,_,preserve⟩ := materialized_certified_visible_row_witness_is_a_genuine_original_counterfit544
    deriveOriginalVisibleCompiler544 read the_actual_chain_seed_checks_both_of_its_unmodified_source_equalities544 made
  exact ⟨m,made,fit,preserve,no⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
