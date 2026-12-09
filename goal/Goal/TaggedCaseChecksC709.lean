import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.TaggedCaseChecksC709

def dataType : EnumDecl := ⟨[[.unit],[.bool]]⟩
def env : Env := ⟨[],[dataType]⟩

def bothTags : List (Pattern × Expr) :=
  [(.ctor 0 0 1,.var 0),(.ctor 0 1 1,.var 0)]

def localMatch : Expr := .lam (.caseE (.var 0) bothTags)
def erasedPattern : Expr := .lam (.caseE (.var 0) [(.ctor 0 0 1,.var 0)])
def invalidPayloadCount : Expr := .lam (.caseE (.var 0) [(.ctor 0 0 0,.lit .unit),
  (.wildcard,.lit .unit)])
def invalidFamily : Expr := .lam (.caseE (.var 0) [(.ctor 0 0 1,.var 0),(.ctor 1 0 1,.var 0),
  (.wildcard,.lit .unit)])
def impossibleScrutinee : Expr := .lam (.caseE (.lit .unit) bothTags)

def succeeds (term : Expr) : Bool :=
  match Impl.infer env term with
  | .ok _ => true
  | _ => false

#guard succeeds localMatch
#guard !succeeds erasedPattern
#guard !succeeds invalidPayloadCount
#guard !succeeds invalidFamily
#guard !succeeds impossibleScrutinee
#guard succeeds (.lam (.caseE (.var 0) [(.ctor 0 0 1,.var 0),(.bind,.var 0)]))

abbrev desiredOutput : MonoTy := .union .unit .bool

theorem authored_typing_for_local_match :
    Typing env localMatch (.arrow (.nominal 0) desiredOutput) := by
  apply LocalTyping.lam
  have seen : BindingTyping env.enums (.parameter (.nominal 0)) (Ty.nominal 0 : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (Ty.nominal 0 : MonoTy))
  have exactHead : LocalTyping env.enums [.parameter (.nominal 0)] (.var 0) (Ty.nominal 0 : MonoTy) :=
    LocalTyping.var rfl seen
  apply ClosedCase.localTypingOfArms env _ (.var 0) 0 bothTags desiredOutput rfl exactHead
  refine ArmsTyping.cons (locals := [.unit]) ⟨rfl,dataType,[.unit],rfl,rfl,rfl,rfl⟩ ?_ ?_
  · exact LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono)
      (fun c d test => ((Order.accepts_union_iff c .unit .bool d).mp test).1)
  · refine ArmsTyping.cons (locals := [.bool]) ⟨rfl,dataType,[.bool],rfl,rfl,rfl,rfl⟩ ?_ ArmsTyping.nil
    exact LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono)
      (fun c d test => ((Order.accepts_union_iff c .unit .bool d).mp test).2)

theorem actual_local_tagged_result :
    ∃ scheme, Impl.infer env localMatch = .ok scheme ∧
      ∀ t, Typing env localMatch t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  have yes : ∃ scheme, Impl.infer env localMatch = .ok scheme := by
    have ran : succeeds localMatch = true := by decide +kernel
    cases actual : Impl.infer env localMatch with
    | error why => simp [succeeds,actual] at ran
    | ok result => exact ⟨result,rfl⟩
  obtain ⟨s,returned⟩ := yes
  exact ⟨s,returned,ApplyPrincipal.returned_is_principal env _ s returned⟩

end Yulang.Goal.TaggedCaseChecksC709
