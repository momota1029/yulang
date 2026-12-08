import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DefaultCaseChecksC709

def blank : Env := ⟨[],[]⟩

def originalInput : Expr := .lam (.caseE (.app (.lam (.var 0)) (.var 0))
    [(.bind,.record [(0,.var 0),(1,.var 1)])])

def wildcardKeepsPosition : Expr := .lam (.caseE (.lit .unit) [(.wildcard,.var 0)])
def wildcardUnusedBad : Expr := .lam (.caseE (.var 20) [(.wildcard,.lit .unit)])
def tags : Env := ⟨[⟨0,.arrow .int .unit⟩,⟨0,.arrow .bool .unit⟩],[]⟩

def bindDoesNotGeneralize : Expr :=
  .lam (.caseE (.lam (.var 0)) [(.bind,
    .record [(0,.app (.var 2) (.app (.var 0) (.lit (.int 2)))),
             (1,.app (.var 3) (.app (.var 0) (.lit (.bool false))))])])

def succeeds (env : Env) (term : Expr) : Bool :=
  match Impl.infer env term with
  | .ok _ => true
  | _ => false

#guard succeeds blank originalInput
#guard succeeds blank wildcardKeepsPosition
#guard !succeeds blank wildcardUnusedBad
-- This is a diagnostic for future search, not a proof that the source is ill-typed.
#guard !succeeds tags bindDoesNotGeneralize

theorem original_bind_type :
    Typing blank originalInput (.arrow .unit (.record (.cons 0 .unit (.cons 1 .unit .nil)))) := by
  apply LocalTyping.lam
  have binder : BindingTyping [] (.parameter .unit) (Ty.unit : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (.unit : MonoTy))
  have anyUnit : BindingTyping [] (.parameter .unit) (Ty.unit : Demand) :=
    BindingTyping.parameter (fun _ _ _ h => h)
  apply DefaultCase.bind (input := .unit)
  · exact LocalTyping.app (input := .unit) (LocalTyping.lam (LocalTyping.var rfl binder))
      (LocalTyping.var rfl anyUnit)
  · exact LocalTyping.record (.cons (LocalTyping.var rfl BindingTyping.mono)
      (.cons (LocalTyping.var rfl binder) .nil))

theorem actual_case_result_is_principal :
    ∃ scheme, Impl.infer blank originalInput = .ok scheme ∧
      ∀ t, Typing blank originalInput t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  have ok : ∃ scheme, Impl.infer blank originalInput = .ok scheme := by
    rw [Impl.infer.eq_1]
    exact ⟨_,rfl⟩
  obtain ⟨scheme,result⟩ := ok
  exact ⟨scheme,result,ApplyPrincipal.returned_is_principal blank _ scheme result⟩

end Yulang.Goal.DefaultCaseChecksC709
