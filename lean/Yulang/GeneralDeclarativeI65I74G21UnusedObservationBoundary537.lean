import Yulang.GeneralDeclarativeI65I74G21GroundedNativeView537
import Yulang.GeneralDeclarativeI65I74G21SameNumberFixture537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRecursiveNominalIntervals (Argument Endpoint ContextDerives ContextDerivesArguments ContextDerivesArgument)
open Core.PresenceGeneration (Comp)
open CommonRoleGraphBisimulation (ObservationallyEqual observe View)

def traceGroundPoint537 : GroundColor537 → Argument Nat
  | .emptyEffect => .inr (.point .empty)
  | .valueBase b => scalarArgument b

def unusedExample537 (b : Inference.Base) : List GroundColor537 :=
  [.emptyEffect,.valueBase b,.emptyEffect,.valueBase .int]

def unusedEndpoint537 (b : Inference.Base) : Endpoint Nat :=
  .nominal 9 ((unusedExample537 b).map traceGroundPoint537)

/-- The existing declared comparison does not read the unused slot.
This is not a choice of the equality used by the language's K2 rule. -/
theorem both_directions_of_declared_comparison_ignore_the_unused_value537
    (a b : Inference.Base) (m : Nat → Comp Common.model) :
    ContextDerives Fixture.table m false (unusedEndpoint537 a) (unusedEndpoint537 b) := by
  refine .nominal (declaration:=Fixture.layout) rfl
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.nil false)))))
  · exact .covariantRow (fun _ h => h)
  · exact .unusedValue _ _ _
  · exact .unusedRow _ _ _
  · exact .invariantValue (.ordinary (Common.subtype_refl _)) (.ordinary (Common.subtype_refl _))
      (.ordinary (Common.subtype_refl _)) (.ordinary (Common.subtype_refl _))

theorem full_ordered_structural_view_is_not_the_same_relation_as_ignoring_unused537
    (m : Nat → Comp Common.model) :
    ContextDerives Fixture.table m false (unusedEndpoint537 .bool) (unusedEndpoint537 .str) ∧
    ContextDerives Fixture.table m false (unusedEndpoint537 .str) (unusedEndpoint537 .bool) ∧
    observe (groundStar537 9 (unusedExample537 .bool)) 2 0 ≠
      observe (groundStar537 9 (unusedExample537 .str)) 2 0 := by
  refine ⟨both_directions_of_declared_comparison_ignore_the_unused_value537 _ _ m,
    both_directions_of_declared_comparison_ignore_the_unused_value537 _ _ m,?_⟩
  intro same
  change View.nominal 9 [.scalar 0,.scalar 3,.scalar 0,.scalar 1] =
    View.nominal 9 [.scalar 0,.scalar 2,.scalar 0,.scalar 1] at same
  cases same

end Yulang.G21OriginalKind535
