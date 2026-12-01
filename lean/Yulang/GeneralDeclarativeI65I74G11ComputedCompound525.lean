import Yulang.GeneralDeclarativeI65I74G11SyntaxReflection525
import Yulang.GeneralDeclarativeI65I74G11CompoundActualSource525

set_option maxHeartbeats 65000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open GeneralDeclarativeI65 (B6OccurrenceAtlas401)
open GeneralDeclarations (Equation)
open GeneralDictionaryAssociatedProvenance (Body)
open WholeMerge517.Fixture

def checkComputedCompound525 (writes : List Check408.Write) : Bool :=
  ((produceExplicitWritesFromSyntax525 compoundFrame525 compound_decl_is_identified525).map
    (WhereAssociated432.compareWrites432 writes)).getD false

theorem all_three_typed_compound_writes_are_computed_from_original_syntax_with_no_atlas_argument525 :
    checkComputedCompound525 expectedCompoundWrites525 = true ∧
    checkComputedCompound525 expectedCompoundWrites525.reverse = false ∧
    checkComputedCompound525 (expectedCompoundWrites525.take 2) = false := by
  decide +kernel

theorem each_repeat_is_typed_from_source_but_only_at_its_own_root_raw_row_and_body525 :
    ((sourceExplicitAtlas525 compoundFrame525).read compoundRequest525 1 ⟨1,by decide +kernel⟩ compoundSecondBody525).isSome = true ∧
    ((sourceExplicitAtlas525 compoundFrame525).read compoundRequest525 1 ⟨2,by decide +kernel⟩ compoundSecondBody525).isSome = true ∧
    ((sourceExplicitAtlas525 compoundFrame525).read compoundRequest525 1 ⟨0,by decide +kernel⟩ compoundSecondBody525).isSome = false ∧
    ((sourceExplicitAtlas525 compoundFrame525).read compoundRequest525 0 ⟨1,by decide +kernel⟩ compoundSecondBody525).isSome = false ∧
    ((sourceExplicitAtlas525 compoundFrame525).read {compoundRequest525 with occurrence := [710,0]}
      1 ⟨1,by decide +kernel⟩ compoundSecondBody525).isSome = false ∧
    ((sourceExplicitAtlas525 compoundFrame525).read compoundRequest525 1 ⟨1,by decide +kernel⟩
      (.explicit {compoundSecondEquation525 with id := 208})).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
