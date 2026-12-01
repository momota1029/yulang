import Yulang.GeneralDeclarativeI65I74NestedInvariantDepth440

set_option backward.isDefEq.respectTransparency false

namespace Yulang.G20OriginalEnd534
open GeneralDeclarativeI65.I72.NestedInvariant440
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals

def unusedValue : Parameter := ⟨.value,.unused⟩

theorem unused_value_stays_unused_under_inherited_invariance :
    effectiveParameter true unusedValue = unusedValue := rfl

theorem opted_unused_point_layer_has_no_nested_comparison_obligation
    {table : Registry} {key : Nat} (declared : table[key]? = some [unusedValue])
    (lower upper : Endpoint Nat) :
    inspectContext table true (pointWrap key lower) (pointWrap key upper) = some [] := by
  change inspectContext table true (.nominal key [.inl (.point lower)])
    (.nominal key [.inl (.point upper)]) = _
  have empty : decomposeContextArguments true [unusedValue]
      [.inl (.point lower)] [.inl (.point upper)] = some [] := rfl
  rw [inspect_context_nominal _ _ _ _ _ _ _ declared empty] <;> rfl

end Yulang.G20OriginalEnd534
