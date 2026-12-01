import Yulang.GeneralDeclarativeI65I74G12ProjectionLocality526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393 mixedRhsNeeds401)
open GeneralDeclarativeWhere319 (Capture)
open ResidualScope508 (actualWriteEquation509)

def DefaultFootprintAgreement526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {i : Fin q.demand.outputs.length} (out : AuthoredOutputSlot526 f i)
    (a b : I72.Model) : Prop :=
  ∀ n k, (n,k) ∈ mixedRhsNeeds401 out.plan → ∀ cap : Capture,
    q.demand.arguments[n]? = some cap →
      projectForKind526 k (a.assignment cap.center) = projectForKind526 k (b.assignment cap.center)

theorem a_default_reads_only_its_typed_projection_at_each_original_used_position526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {f : AuthoredBodyFrame393 s q}
    {i : Fin q.demand.outputs.length} (out : AuthoredOutputSlot526 f i)
    (a b : I72.Model) (r n : Nat) (rhs : Roles.Term) (default : out.body = .default r n rhs)
    (agree : DefaultFootprintAgreement526 out a b) :
    actualWriteEquation509 a out.wire = actualWriteEquation509 b out.wire := by
  have eq : AgreeOnProjections526 (PositionalRead526 q a) (PositionalRead526 q b)
      (mixedRhsNeeds401 out.plan) := by
    intro k j hit u
    unfold PositionalRead526
    cases h : q.demand.arguments[j]? with
    | none => rfl
    | some cap => exact congrArg some (agree j k hit cap h)
  have sameValue := the_typed_evaluation_uses_only_its_own_needed_kind_projections526 _ _ out.plan eq
  obtain ⟨x,old,left⟩ := the_ordinary_serialized_write_of_a_real_default_evaluates_at_its_fixed_target_from_centers_only526
    out a r n rhs default
  obtain ⟨y,new,right⟩ := the_ordinary_serialized_write_of_a_real_default_evaluates_at_its_fixed_target_from_centers_only526
    out b r n rhs default
  rw [sameValue] at left
  cases Option.some.inj (left.symm.trans right)
  exact old.trans new.symm

theorem a_closed_role_default_rhs_does_not_read_any_model_coordinates526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {i : Fin q.demand.outputs.length} (out : AuthoredOutputSlot526 f i)
    (r n : Nat) (rhs : Roles.Term) (default : out.body = .default r n rhs)
    (closed : mixedRhsNeeds401 out.plan = []) (a b : I72.Model) :
    actualWriteEquation509 a out.wire = actualWriteEquation509 b out.wire := by
  apply a_default_reads_only_its_typed_projection_at_each_original_used_position526 out a b r n rhs default
  intro j k hit
  rw [closed] at hit
  cases hit

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
