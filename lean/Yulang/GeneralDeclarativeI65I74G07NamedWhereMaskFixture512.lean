import Yulang.GeneralDeclarativeI65I74G07NamedWhereMaskDiagnostic512
import Yulang.GeneralDeclarativeI65I74ResidualNamedFixture508

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Fixture508

def exactPreviewAfterSecondMask512 : NestedMaskPreview512 :=
  ⟨[(50,int508)],.exact⟩

def checkRealNamedPreview512 (k : G07UseKey508) (w : NamedPaths508)
    (lower upper : NestedMaskPreview512) : Bool :=
  checkNamedWhereMaskPreview512 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact)
    k w [30] lower upper

theorem actual_named_where_keeps_its_ordinal_and_original_slot_under_the_nested_preview512 :
    checkRealNamedPreview512 actualUse508.key (namedWire508 2 3)
      exactPreviewAfterSecondMask512 exactPreviewAfterSecondMask512 = true ∧
    actualUse508.key.actualChildArgument = (21,21,21) ∧ actualUse508.key.child = [61,3,0] :=
  by decide +kernel

theorem same_typed_nested_preview_cannot_authorize_the_other_named_slot_or_occurrence512 :
    checkRealNamedPreview512 {actualUse508.key with actualChildArgument := (22,22,22)} (namedWire508 4 5)
      exactPreviewAfterSecondMask512 exactPreviewAfterSecondMask512 = false ∧
    checkRealNamedPreview512 {actualUse508.key with child := [61,3,1]} (namedWire508 2 3)
      exactPreviewAfterSecondMask512 exactPreviewAfterSecondMask512 = false := by decide +kernel

theorem a_correct_named_receipt_does_not_validate_a_false_nested_endpoint512 :
    checkRealNamedPreview512 actualUse508.key (namedWire508 2 3)
      ⟨[(30,str508),(50,int508)],.exact⟩ exactPreviewAfterSecondMask512 = false ∧
    checkRealNamedPreview512 actualUse508.key (namedWire508 2 3)
      exactPreviewAfterSecondMask512 ⟨[(50,int508)],.width⟩ = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Fixture508
