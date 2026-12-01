import Yulang.GeneralDeclarativeI65I74G21ActualOriginalUnionFrame542
import Yulang.GeneralDeclarativeI65I74G21DesugaredAuthoredCompiler541

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (Model)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

def compileUnionViewsAfterProvedRequiredDesugaring542 (views : List AuthoredNominal) :
    Option FullUnionViewPairs542 :=
  compileFullUnionAuthoredVisible542 (views.map desugarAuthoredView541)

theorem arbitrary_row_view_compilation_after_required_desugaring_checks_the_original_literal_values542
    {views : List AuthoredNominal} {pairs : FullUnionViewPairs542}
    (ready : compileUnionViewsAfterProvedRequiredDesugaring542 views = some pairs) (m : Model) :
    FullUnionPairsHold542 m.assignment pairs ↔ AuthoredViewAgreement540 m.assignment views :=
  (full_union_visible_compiler_preserves_actual_same_place_agreement542 ready m).trans
    (desugaring_each_view_preserves_exact_independent_same_slot_agreement541 m.assignment views)

def distinctOriginalUnionAndRequiredViews542 : List AuthoredNominal :=
  [⟨42,31,9,[.value (.required 19 (.base .int)),.row (.join (.var 5) (.var 13))]⟩,
   ⟨42,31,9,[.value (.record 19 (.base .int) .emptyRecord),.row (.var 19)]⟩]

theorem two_distinct_union_operands_can_be_kept_through_verified_required_expansion542 :
    (compileFullUnionAuthoredVisible542 distinctOriginalUnionAndRequiredViews542).isSome = false ∧
    (compileUnionViewsAfterProvedRequiredDesugaring542 distinctOriginalUnionAndRequiredViews542).map List.length =
      some 4 := by decide

end Yulang.G21OriginalKind535
