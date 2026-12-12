import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ConstructorChecksC709

def oneTag : EnumDecl := ⟨[[.unit],[]]⟩
def scope : Env := ⟨[],[oneTag]⟩

def closedCtor : Expr := .lam (.ctor 0 1)
def fromInput : Expr := .lam (.app (.ctor 0 0) (.var 0))
def boundCtor : Expr := .lam (.letE (.ctor 0 0) (.app (.var 0) (.var 1)))
def invalidCtor : Expr := .lam (.ctor 0 2)
def invalidArgument : Expr := .lam (.app (.ctor 0 0) (.lit (.bool true)))

def succeeds (term : Expr) : Bool :=
  match Impl.infer scope term with
  | .ok _ => true
  | _ => false

#guard succeeds closedCtor
#guard succeeds fromInput
#guard succeeds boundCtor
#guard !succeeds invalidCtor
#guard !succeeds invalidArgument

theorem parameter_flows_to_authored_payload :
    Typing scope fromInput (.arrow .unit (.nominal 0)) := by
  apply LocalTyping.lam
  apply LocalTyping.app (input := .unit)
  · exact LocalTyping.ctor (decl := oneTag) (args := [.unit]) rfl rfl
  · exact LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))

theorem actual_payload_return_is_principal :
    ∃ scheme, Impl.infer scope fromInput = .ok scheme ∧
      ∀ t, Typing scope fromInput t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  have got : ∃ scheme, Impl.infer scope fromInput = .ok scheme := by
    exact Impl.complete_infer _ _ _ parameter_flows_to_authored_payload
  obtain ⟨s,r⟩ := got
  exact ⟨s,r,ApplyPrincipal.returned_is_principal scope _ s r⟩

end Yulang.Goal.ConstructorChecksC709
