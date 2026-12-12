import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FloatCaseChecksC710

def env : Env := ⟨[⟨0,.arrow .int .bool⟩],[⟨[[],[.int,.unit]]⟩]⟩

def ignored : Expr := .app (.lam (.var 0)) (.lit .unit)
def hidden (fn owner : Nat) : Expr := .app (.var fn) (.letE ignored (.var (owner+1)))

def inDefaultArms : Expr :=
  .lam (.caseE (.lit .unit) [(.wildcard,hidden 1 0),(.bind,hidden 2 1)])

def inTaggedArms : Expr :=
  .lam (.caseE (.ctor 0 0) [(.ctor 0 0 0,hidden 1 0),(.ctor 0 1 2,hidden 3 2)])

def inComputedRhs : Expr :=
  .lam (.letE (hidden 1 0) (.var 0))

def fromValueRhs : Expr :=
  .lam (.letE (.lam (hidden 2 1)) (.app (.var 0) (.lit .unit)))

def invalidHiddenIndex : Expr :=
  .lam (.caseE (.lit .unit) [(.wildcard,hidden 1 0),(.bind,hidden 2 20)])

def enters (program : Expr) : Bool :=
  match Impl.infer env program with | .ok _ => true | _ => false

def rawEnters (program : Expr) : Bool :=
  (MixedMono.runLexical env program).isSome

#guard !rawEnters inDefaultArms
#guard !rawEnters inTaggedArms
#guard !rawEnters inComputedRhs
#guard enters inDefaultArms
#guard enters inTaggedArms
#guard enters inComputedRhs
#guard !enters invalidHiddenIndex

theorem source_default_typing : Typing env inDefaultArms (.arrow .int .bool) := by
  apply LocalTyping.lam
  have unitIgnored (ctx : List Binding) : LocalTyping env.enums ctx ignored .unit :=
    LocalTyping.app (input := .unit)
      (LocalTyping.lam (LocalTyping.var rfl
        (BindingTyping.parameter (PolarView.demandView_guarantees (.unit : MonoTy)))))
      (LocalTyping.check (LocalTyping.lit (value := .unit))
        (by change Accepts CastTable.empty (.unit : MonoTy) (.unit : Demand)
            exact (GroundCheck.accepts_iff _ _).mp rfl))
  have fnChoice : (⟨0,.arrow .int .bool⟩ : Signature).Instance (.arrow .int .bool) :=
    ComputedLet.signature_instance (.arrow .int .bool)
  have first : LocalTyping env.enums (.parameter .int::env.locals.map Binding.signature) (hidden 1 0) .bool :=
    LocalTyping.app (LocalTyping.var rfl (BindingTyping.signature fnChoice))
      (LocalTyping.letMono (unitIgnored _) (LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))))
  have next : LocalTyping env.enums (.mono .unit::.parameter .int::env.locals.map Binding.signature)
      (hidden 2 1) .bool :=
    LocalTyping.app (LocalTyping.var rfl (BindingTyping.signature fnChoice))
      (LocalTyping.letMono (unitIgnored _) (LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))))
  apply ClosedCase.localTypingWithCover env _ (.lit .unit) .unit .bool
    [(.wildcard,hidden 1 0),(.bind,hidden 2 1)] (by simp)
  · exact Or.inl ⟨(.wildcard,hidden 1 0),List.mem_cons_self,rfl⟩
  · exact LocalTyping.lit
  · exact ArmsTyping.cons (locals := []) rfl first
      (ArmsTyping.cons (locals := [.unit]) rfl next ArmsTyping.nil)

def doubleComputed : Expr :=
  .lam (.app (.var 1) (.letE ignored (.letE ignored (.var 2))))

def mixedValueStack : Expr :=
  .lam (.app (.var 1) (.letE (.lit .unit) (.letE ignored (.var 2))))

def twoValueBinders : Expr :=
  .lam (.app (.var 1) (.letE (.lam (.var 0)) (.letE (.lit (.int 2)) (.var 2))))

def twoInvalid : Expr :=
  .lam (.app (.var 1) (.letE ignored (.letE (.var 20) (.var 2))))

#guard !rawEnters doubleComputed
#guard !rawEnters mixedValueStack
#guard !rawEnters twoValueBinders
#guard enters doubleComputed
#guard enters mixedValueStack
#guard enters twoValueBinders
#guard !enters twoInvalid

theorem actual_mixed_value_stack_covers :
    ∃ scheme, Impl.infer env mixedValueStack = .ok scheme ∧
      ∀ t, Typing env mixedValueStack t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  have accepted : ∃ scheme, Impl.infer env mixedValueStack = .ok scheme := by
    have yes : (Impl.infer env mixedValueStack).isOk = true := by decide +kernel
    cases returned : Impl.infer env mixedValueStack with
    | error err => simp [returned,Except.isOk,Except.toBool] at yes
    | ok scheme => exact ⟨scheme,rfl⟩
  obtain ⟨scheme,fact⟩ := accepted
  exact ⟨scheme,fact,ApplyPrincipal.returned_is_principal _ _ _ fact⟩

#print axioms actual_mixed_value_stack_covers
#print axioms source_default_typing
end Yulang.Goal.FloatCaseChecksC710
