import Goal.ChecksC705

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineChecksC709

open ChecksC705

def noLocals : Env := ⟨[],[]⟩

def succeeds (e : Expr) : Bool :=
  match Impl.infer noLocals e with
  | .ok _ => true
  | .error _ => false

def unused : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1))) (.lit .unit))
def unusedBroken : Expr := .lam (.letE (.lam (.var 9)) (.lit .unit))

def twice : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
  (.record [(0,.app (.var 0) (.lit (.int 7))),(1,.app (.var 0) (.lit (.bool true)))]))

def deeper : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
  (.lam (.record [(0,.app (.var 1) (.lit .unit)),(1,.var 0),(2,.var 2)])))

#guard succeeds innerCapturingApplication
#guard succeeds unused
#guard !succeeds unusedBroken
#guard succeeds twice
#guard succeeds deeper

theorem formerly_rejected_has_return :
    ∃ scheme, Impl.infer noLocals innerCapturingApplication = .ok scheme := by
  rw [Impl.infer.eq_1]
  exact ⟨_,rfl⟩

theorem formerly_rejected_covers_every_type :
    ∀ (ty : MonoTy), Typing noLocals innerCapturingApplication ty →
      ∃ scheme u, Impl.infer noLocals innerCapturingApplication = .ok scheme ∧
        scheme.Instance u ∧ Subtype u ty := by
  intro ty typed
  obtain ⟨scheme,inferred⟩ := formerly_rejected_has_return
  obtain ⟨u,model,below⟩ := ApplyPrincipal.returned_is_principal noLocals _ scheme inferred ty typed
  exact ⟨scheme,u,inferred,model,below⟩

end Yulang.Goal.InlineChecksC709
