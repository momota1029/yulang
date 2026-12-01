import Yulang.GeneralDeclarativeI65I74RigidStepSemanticTransport504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Models environment)
open GeneralNominalCenteredHeadMatExpressions (Expr value)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open CommonNominalFullCarrier (Equivalent Ty)
open FiniteWorklist (Path)

/-- Every synchronized ordinary step preserves equivalence. A physical
chase uses the exact ordinary equation in the old fit, not any output
readiness authority; readiness of the endpoint clash remains separate. -/
theorem equivalent_start_values_stay_equivalent_along_every_paired_ordinary_path504
    {s : GeneralDeclarativeHead320.State} (m : Assignment) (fit : Models s m)
    (vars : Mode → Nat → Ty) {start finish : Expr × Expr}
    (path : Path (pairedOriginNext503 s.equations) start finish) :
    Equivalent (value vars .actual start.1) (value (environment m) .actual start.2) →
    Equivalent (value vars .actual finish.1) (value (environment m) .actual finish.2) := by
  induction path with
  | nil => exact id
  | cons edge _ ih =>
    intro same
    apply ih
    rcases List.mem_append.mp edge with chase | structural
    · obtain ⟨name,hs,hname,hrow⟩ := an_existing_raw_chase_does_not_advance_the_written_location503 chase
      rw [hs,hname] at same
      exact eqv_trans same (fit.2 _ hrow)
    · obtain ⟨step,one,two⟩ := a_synchronized_move_recovers_one_actual_action_on_both_sides503 structural
      exact same_ordinary_rigid_step_preserves_model_equivalence504 vars _ one two same

theorem same_original_written_and_physical_probes_carry_the_same_old_model_value504
    {s : GeneralDeclarativeHead320.State} (m : Assignment) (fit : Models s m)
    (vars : Mode → Nat → Ty) {written physical leaf target : Expr} {path : List OriginProbeStep502}
    (source : OriginProbe502 [] written path leaf)
    (seen : OriginProbe502 s.equations physical path target)
    (same : Equivalent (value vars .actual written) (value (environment m) .actual physical)) :
    Equivalent (value vars .actual leaf) (value (environment m) .actual target) :=
  equivalent_start_values_stay_equivalent_along_every_paired_ordinary_path504 m fit vars
    (any_two_original_probes_with_same_actions_yield_a_paired_graph_path503 source seen) same

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
