import Yulang.GeneralDeclarativeI65I74G07C410HybridRankFixture511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeHead320 (Models Equation environment)
open GeneralDeclarativeBounds319 (Bound bound_sound)
open GeneralNominalCenteredHeadMatExpressions (Expr value)
open CommonNominalFullCarrier (Ty Subtype subtype_trans record)
open CommonNominalFullDemand (Environment AcceptAt ProbeAt ProducerLeAt)

private def observationEnvironment512 : Environment Common.Row :=
  ⟨fun _ => .bottom,fun _ => []⟩

theorem an_actual_record_cannot_satisfy_the_original_int_scalar_demand512
    (label : Nat) (payload tail : Ty) :
    ¬ Subtype (record label payload tail) (.base .int) := by
  intro below
  have test : AcceptAt Common.rowLe 0 observationEnvironment512 (.base .int) (.atom (.base .int)) := by
    intro obs same
    change obs = .base .int at same
    subst obs
    rfl
  have impossible := below 0 0 observationEnvironment512 (.atom (.base .int)) test (.base .int) rfl
  change False at impossible
  exact impossible

theorem an_original_root_to_int_bound_conflicts_with_its_two_literal_rows512
    (s : Raw511) (root label intSlot other strSlot : Nat)
    (recordAt : (⟨root, ClosedResidual415.wholeExpr label intSlot other strSlot⟩ : Equation) ∈ s.equations)
    (intAt : OpenTail414.intRow intSlot ∈ s.equations)
    (between : Bound s.normal root intSlot) :
    ¬ ∃ m : Assignment, Models s m := by
  rintro ⟨m,fits⟩
  have readRecord := fits.2 _ recordAt
  have readInt := fits.2 _ intAt
  have bound := bound_sound m fits.1 between
  have conflict := subtype_trans readRecord.2 (subtype_trans bound readInt.1)
  exact an_actual_record_cannot_satisfy_the_original_int_scalar_demand512 _ _ _ conflict

namespace HybridRankFixture511
open LegacyFixture511

theorem the_closed_shape_with_the_extra_raw_rank_gap_has_no_ordinary_fitting_model512 :
    ¬ ∃ m : Assignment, Models sameClosedSourceWithExtraRawProofOrder511 m := by
  exact an_original_root_to_int_bound_conflicts_with_its_two_literal_rows512
    sameClosedSourceWithExtraRawProofOrder511 0 20 1 21 2
    (List.mem_append_left _ List.mem_cons_self)
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (.interval List.mem_cons_self)

end HybridRankFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
