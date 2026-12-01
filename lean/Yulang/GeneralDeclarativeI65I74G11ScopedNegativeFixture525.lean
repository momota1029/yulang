import Yulang.GeneralDeclarativeI65I74G11ScopedSourceTotal525
import Yulang.GeneralDeclarativeI65I74G11ActualRowValueSyntax525

set_option maxHeartbeats 65000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open GeneralDeclarativeWitnessConstructorModes357 (readUse)
open GeneralDeclarationPatterns (normalize)

/-- The annotation compiler does not infer a new row parameter, invent
an absent declaration, or manufacture a runtime variance table. -/
theorem genuine_ref_presence_cannot_replace_the_exact_arity_kind_or_mode_table525 :
    (readUse realRefCore525.current.environment 5 2).isSome = true ∧
    (compilePresentB6Plan525 realRefCore525 false (normalize realRefRhs525)).isSome = true ∧
    (compilePresentB6Plan525 {realRefCore525 with modes := []} false (normalize realRefRhs525)).isSome = false ∧
    (compilePresentB6Plan525 realRefCore525 false (.app 5 [.var 3])).isSome = false ∧
    (compilePresentB6Plan525 realRefCore525 false (.app 6 [.var 3,.var 4])).isSome = false ∧
    (compilePresentB6Plan525 realRefCore525 false (.app 5 [.variant 11 (.var 3),.var 4])).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
