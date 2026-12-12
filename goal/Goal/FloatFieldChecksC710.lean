import Goal.FloatCaseChecksC710

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FloatFieldChecksC710

open FloatCaseChecksC710

def one : Expr :=
  .lam (.app (.var 1) (.field (.letE ignored (.var 1)) 0))

def two : Expr :=
  .lam (.app (.var 1) (.field (.letE (.lam (.var 0)) (.letE ignored (.var 2))) 0))

def malformed : Expr :=
  .lam (.app (.var 1) (.field (.letE (.var 20) (.var 1)) 0))

#guard !rawEnters one
#guard !rawEnters two
#guard enters one
#guard enters two
#guard !enters malformed

theorem same_binders_and_label_after_float :
    FloatComputedArgument.under 1 one =
      .lam (.letE ignored (.app (.var 2) (.field (.var 1) 0))) := rfl

theorem source_is_typed :
    Typing env one (.arrow (.record (.cons 0 .int .nil)) .bool) := by
  apply LocalTyping.lam
  have chooseFn : (⟨0,.arrow .int .bool⟩ : Signature).Instance (.arrow .int .bool) :=
    ComputedLet.signature_instance (.arrow .int .bool)
  apply LocalTyping.app (LocalTyping.var rfl (BindingTyping.signature chooseFn))
  apply LocalTyping.check (source := .int)
  · apply LocalTyping.field
    have okIgnored : LocalTyping env.enums (.parameter (.record (.cons 0 .int .nil))::
        env.locals.map Binding.signature) ignored .unit :=
      LocalTyping.app (input := .unit)
        (LocalTyping.lam (LocalTyping.var rfl
          (BindingTyping.parameter (PolarView.demandView_guarantees (.unit : MonoTy)))))
        (LocalTyping.check (LocalTyping.lit (value := .unit))
          ((GroundCheck.accepts_iff (.unit : MonoTy) (.unit : Demand)).mp rfl))
    exact LocalTyping.letMono okIgnored (LocalTyping.var rfl
      (BindingTyping.parameter (PolarView.demandView_guarantees (.record (.cons 0 .int .nil) : MonoTy))))
  · exact (GroundCheck.accepts_iff (.int : MonoTy) (.int : Demand)).mp rfl

theorem actual_hidden_projection_covers :
    ∃ scheme, Impl.infer env one = .ok scheme ∧
      ∀ t, Typing env one t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  have found : ∃ s, Impl.infer env one = .ok s := by
    exact Impl.complete_infer _ _ _ source_is_typed
  obtain ⟨s,h⟩ := found
  exact ⟨s,h,ApplyPrincipal.returned_is_principal _ _ _ h⟩

#print axioms same_binders_and_label_after_float
#print axioms source_is_typed
#print axioms actual_hidden_projection_covers
end Yulang.Goal.FloatFieldChecksC710
