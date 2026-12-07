import Yulang.I142ResolvedCoreSound677

namespace Yulang.I142.C677.SoundAudit

open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Declaration)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private def ping : Declaration Empty := ⟨0, 19, [], .base .unit, .base .bool⟩
private def pong : Declaration Empty := ⟨0, 23, [], .base .unit, .base .bool⟩

private def externalLet : Input 1 :=
  ⟨[ping, pong], [⟨.base .int, [19]⟩], .letE (.var 0) (.lit .unit)⟩

private def handlesPermitted : Input 1 :=
  ⟨[ping, pong], [⟨.arrow (.base .bool) .empty (.base .bool) .empty, []⟩],
    .app (.var 0) (.handler (.only [19]) 0 (.request 0 (.lit .unit)) (.var 0) (.lit .bool))⟩

theorem external_let_actual_member_typed :
    ∃ a ∈ (infer externalLet).alternatives,
      ∀ (rows : a.RParameters) (values : a.VParameters),
        Declarative externalLet (a.instantiate rows values) := by
  have checked : externalLet.Admissible := by
    unfold Input.Admissible externalLet
    decide +kernel
  have nonempty : (infer externalLet).alternatives.isEmpty = false := by decide +kernel
  cases he : (infer externalLet).alternatives with
  | nil => simp [he] at nonempty
  | cons a rest =>
    have member : a ∈ (infer externalLet).alternatives := by simp [he]
    exact ⟨a, by simp, resolved_recursive_core_sound142 1 _ checked a member⟩

theorem permission_actual_member_typed :
    ∃ a ∈ (infer handlesPermitted).alternatives,
      ∀ (rows : a.RParameters) (values : a.VParameters),
        Declarative handlesPermitted (a.instantiate rows values) := by
  have checked : handlesPermitted.Admissible := by
    unfold Input.Admissible handlesPermitted
    decide +kernel
  have nonempty : (infer handlesPermitted).alternatives.isEmpty = false := by decide +kernel
  cases he : (infer handlesPermitted).alternatives with
  | nil => simp [he] at nonempty
  | cons a rest =>
    have member : a ∈ (infer handlesPermitted).alternatives := by simp [he]
    exact ⟨a, by simp, resolved_recursive_core_sound142 1 _ checked a member⟩

end Yulang.I142.C677.SoundAudit

#print axioms Yulang.I142.C677.external_context_related
#print axioms Yulang.I142.C677.raw_models_exact142
#print axioms Yulang.I142.C677.infer_members_checked_models142
#print axioms Yulang.I142.C677.resolved_recursive_core_sound142
#print axioms Yulang.I142.C677.SoundAudit.external_let_actual_member_typed
#print axioms Yulang.I142.C677.SoundAudit.permission_actual_member_typed
