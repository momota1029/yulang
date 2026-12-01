import Yulang.GeneralDeclarativeI65I74G21ActualVisiblePreflightFixture544
import Yulang.CommonNominalFullConstructors

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (Fits)
open CommonNominalFullCarrier (Ty Subtype Equivalent subtype_refl)
open Core.PresenceGeneration (TyTerm)

def duplicateIntVisibleTerm544 : TyTerm Nat := .union (.base .int) (.base .int)

theorem mutual_actual_value_subtyping_does_not_supply_original_literal_visible_equality544 :
    ∀ m : AuthoredAssignment541,
      Equivalent ((TyTerm.base .int : TyTerm Nat).eval CommonNominalFullCarrier.model m)
        (duplicateIntVisibleTerm544.eval CommonNominalFullCarrier.model m) ∧
      ¬ sameActualAuthoredValue544 (.base .int) duplicateIntVisibleTerm544 m := by
  intro m
  let t : Ty := .base .int
  have fwd : Subtype t (.union t t) := by
    intro depth
    exact CommonNominalFullDemand.producerLe_union_left _ _
  have back : Subtype (.union t t) t :=
    (CommonNominalFullCarrier.common_union_is_join t t t).mpr ⟨subtype_refl _,subtype_refl _⟩
  refine ⟨⟨fwd,back⟩,?_⟩
  intro same
  change (CommonNominalSyntax.Layer.base .int : Ty) = .union (.base .int) (.base .int) at same
  cases same

theorem the_real_visible_preflight_rejects_duplicate_union_as_literal_equality_not_as_subtyping544 :
    preflightMixedVisible544 (realMixedOriginalFrame544 (.base .int) duplicateIntVisibleTerm544) =
      .inconsistentRigidValue ∧
    ¬ ∃ m, Fits (realMixedOriginalFrame544 (.base .int) duplicateIntVisibleTerm544) m :=
  ⟨rfl,visible_preflight_only_reports_inconsistency_when_the_original_fit_is_impossible544 (Or.inr rfl)⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
