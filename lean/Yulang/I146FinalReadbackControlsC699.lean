import Yulang.I146ClosedHigherEntryC699

/-! At the end of the experimental series, the annotation still
replays a real residual and renders the same head/tail scheme.
All other visible comparison results are carried literally, not
re-inferred using their expected types. -/
namespace Yulang.I146.C699.Local.ClosedHigher

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I144
open C690.Fragment (Program)
open C695 (Receipt)
open C695.FamilyHandoff (run start)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port explicitStop only_stop_actual_deferred_assembly
  auditedDisplay comparison auto_callback_checked port_quantifiers)
open Yulang.I146.C699.Local.Seed.Covariant (family_display_really_identical all_eight_automatic_and_exact)
open Yulang.I146.C699.Local.ScalarLambda (preserves_selected)

theorem unified_preserves_covariant (i : Program s n) (rd : Readback (Port n))
    (h : Seed.Covariant.covariantDisplay i = some rd) :
    unifiedDisplay i = some rd :=
  unified_keeps_previously_visible _ _ (preserves_selected _ _ h)

theorem checked_annotated_callback_replays_with_uniform_head_tail :
    ∃ (r : Receipt (Program.family (s := 1) explicitStop)) (rd : Readback (Port 1)),
      start explicitStop = .deferred r.before ∧ run explicitStop = .resumed r ∧
      unifiedDisplay (.family (s := 1) explicitStop) = some rd ∧
      (∀ v out, (r.before.Holds v out ↔ ∃ ρ, rd.Up 1 ρ out) ∧
        (r.plan.Up v out ↔ ∃ ρ, rd.Up 1 ρ out)) ∧
      ∀ arity out,
        (∃ value tail, Comp.le Common.model (saturated [71] (.base .unit,Common.rowEmpty) value .unit tail) out) ↔
        ∃ ρ, rd.Up arity ρ out := by
  obtain ⟨r,rd,resumed,pending,shown,all⟩ := only_stop_actual_deferred_assembly
  obtain ⟨reference,_,check⟩ := auto_callback_checked
  have same : checked [71] comparison = some rd := by
    have explicitView : auditedDisplay (Program.family (s := 1) explicitStop) = checked [71] comparison := rfl
    rwa [← explicitView]
  exact ⟨r,rd,pending,resumed,unified_preserves_covariant _ _
    ((family_display_really_identical _).trans shown),all,port_quantifiers [71] 0 .unit rd same⟩

theorem wrong_permission_still_no_unified_view :
    unifiedDisplay (Program.family (s := 1) noPermission) = none := rfl

end Yulang.I146.C699.Local.ClosedHigher
