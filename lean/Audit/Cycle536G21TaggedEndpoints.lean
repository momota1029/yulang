import Yulang.GeneralDeclarativeI65I74G21TaggedEndpoints536
import Yulang.GeneralDeclarativeI65I74G21MixedFixture535

namespace Yulang.G21OriginalKind535.Fixture

theorem same_numeric_name_remains_row_or_value_at_its_own_source_slot536 :
    (readTaggedSlot536 9 left right ⟨0,rowCov⟩).map TaggedNativeSlot536.lowerArg = some (row 5) ∧
    (readTaggedSlot536 9 left right ⟨3,valueInv⟩).map TaggedNativeSlot536.lowerArg = some (val 5) ∧
    readTaggedSlot536 9 left right ⟨0,valueInv⟩ = none ∧
    readTaggedSlot536 9 left right ⟨3,rowCov⟩ = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end Yulang.G21OriginalKind535.Fixture

#print axioms Yulang.G21OriginalKind535.tagged_slot_read_is_exact_on_both_native_sides536
#print axioms Yulang.G21OriginalKind535.successful_projector_supplies_every_original_tagged_endpoint_argument536
#print axioms Yulang.G21OriginalKind535.Fixture.same_numeric_name_remains_row_or_value_at_its_own_source_slot536
