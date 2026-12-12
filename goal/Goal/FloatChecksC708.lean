import Goal.ChecksC705
import Goal.MixedAliasChecksC708

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FloatChecksC708

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open ChecksC706 ChecksC707 MixedChecksC708

theorem argument_uses_the_old_parameter_after_floating :
    FloatComputedArgument.under 1 argumentWithTailParameter =
      .lam (.letE (knownId .unit) (.app (.var 2) (.var 1))) := rfl

abbrev tailPacket : Scheme := ⟨7,[
  .subtype (.arrow (.param 2) (.param 2)) (.arrow (.param 0) (.param 1)),
  .accepts .unit (.param 0),
  .subtype (.arrow .bool .int) (.arrow (.param 3) (.param 4))],
  .arrow (.param 3) (.param 4)⟩

theorem deferred_negative_tail_now_returns :
    Impl.infer projectionCallEnv argumentWithTailParameter = .ok tailPacket := by
  decide +kernel

private def fieldAt (p : Polarity) (i : Fin 7) : Ty Empty p :=
  if i.val<3 then .unit else if i.val=4 then .int else .bool

private theorem coherent : Intro.Compatible fieldAt := by
  intro i c k q seen
  by_cases h : i.val<3
  · simp [fieldAt,h] at seen ⊢
    exact PolarView.demandView_guarantees (.unit : MonoTy) c k q seen
  · by_cases e : i.val=4
    · simp [fieldAt,e] at seen ⊢
      exact PolarView.demandView_guarantees (.int : MonoTy) c k q seen
    · simp [fieldAt,h,e] at seen ⊢
      exact PolarView.demandView_guarantees (.bool : MonoTy) c k q seen

theorem original_call_has_bool_to_int :
    Typing projectionCallEnv argumentWithTailParameter (.arrow .bool .int) := by
  have model : tailPacket.Instance (.arrow .bool .int) :=
    LexicalWitness.checked_instance tailPacket fieldAt coherent rfl
  exact (Impl.implemented_returns_are_sound _ _ _ deferred_negative_tail_now_returns).2 _ model

def badArgument : Expr := .lam (.app (.var 1) (.letE (.app count count) (.var 1)))

theorem value_code_is_not_rewritten_when_its_binder_moves :
    FloatComputedArgument.commute 2 (.var 1) (.letE idExpr (.var 1)) =
      .letE idExpr (.app (.var 2) (.var 1)) := rfl

#guard succeeds projectionCallEnv argumentWithTailParameter
#guard !succeeds projectionCallEnv badArgument
#guard succeeds projectionCallEnv (.lam (.record
  [(0, .app (.var 1) (.letE (knownId .unit) (.var 1))), (1,.var 0)]))

end Yulang.Goal.FloatChecksC708
