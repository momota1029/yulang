import Goal.ComputedLet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SingleCase

/-- The frozen default-pattern tests: a wildcard has no binding and a
binding pattern exposes exactly one value of the scrutinee's type. -/
theorem wildcard_sound (env : Env) (e body : Expr) (t out : MonoTy)
    (src : Typing env e t) (arm : Typing env body out) :
    Typing env (.caseE e [(.wildcard,body)]) out := by
  refine LocalTyping.caseE src (by simp) ?_ ?_
  · exact Or.inl ⟨(.wildcard,body),List.mem_cons_self,rfl⟩
  · exact ArmsTyping.cons (locals := []) rfl arm ArmsTyping.nil

theorem bind_sound (env : Env) (e body : Expr) (t out : MonoTy)
    (src : Typing env e t) (arm : LocalTyping env.enums
      (.mono t::env.locals.map Binding.signature) body out) :
    Typing env (.caseE e [(.bind,body)]) out := by
  refine LocalTyping.caseE src (by simp) ?_ ?_
  · exact Or.inl ⟨(.bind,body),List.mem_cons_self,rfl⟩
  · exact ArmsTyping.cons (locals := [t]) rfl arm ArmsTyping.nil

private def Readback (enums : List EnumDecl) (ctx : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .demand, _ => True
  | .producer, out =>
    match e with
    | .caseE scrut arms => ∃ input result : MonoTy, LocalTyping enums ctx scrut input ∧
      ArmsTyping enums ctx input arms result ∧ Subtype result out
    | _ => True

private theorem expose {enums : List EnumDecl} {ctx : List Binding} {e : Expr} {p : Polarity}
    {type : Ty Empty p} (typed : LocalTyping enums ctx e type) : Readback enums ctx e type := by
  apply LocalTyping.rec (motive_1 := fun scope term {_} typ _ => Readback enums scope term typ)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> intros <;> exact True.intro
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case field => intro p; cases p <;> intros <;> exact True.intro
  case caseE =>
    intro c scrut t arms u original _ _ branches _ _
    exact ⟨t,u,original,branches,Order.subtype_refl _⟩
  case subsume =>
    intro c e t u _ below ih
    cases e with
    | caseE src arms =>
      obtain ⟨s,r,h,b,low⟩ := ih
      exact ⟨s,r,h,b,Order.subtype_trans low below⟩
    | _ => exact True.intro

theorem local_case_view {enums : List EnumDecl} {ctx : List Binding} (src : Expr)
    (arms : List (Pattern × Expr)) (target : MonoTy)
    (typed : LocalTyping enums ctx (.caseE src arms) target) :
    ∃ input result : MonoTy, LocalTyping enums ctx src input ∧
      ArmsTyping enums ctx input arms result ∧ Subtype result target :=
  expose typed

theorem case_view (env : Env) (src : Expr) (arms : List (Pattern × Expr)) (target : MonoTy)
    (typed : Typing env (.caseE src arms) target) :
    ∃ input result : MonoTy, Typing env src input ∧
      ArmsTyping env.enums (env.locals.map Binding.signature) input arms result ∧ Subtype result target :=
  expose typed

theorem wildcard_covers (env : Env) (e body : Expr) (out : MonoTy)
    (typed : Typing env (.caseE e [(.wildcard,body)]) out) :
    ∃ t, Typing env e t ∧ Typing env body out := by
  obtain ⟨src,result,read,arms,low⟩ := expose typed
  cases arms with
  | cons selected arm _ =>
    have shape : _ = ([] : List MonoTy) := selected
    rw [shape] at arm
    exact ⟨src,read,LocalTyping.subsume arm low⟩

theorem bind_covers (env : Env) (e body : Expr) (out : MonoTy)
    (typed : Typing env (.caseE e [(.bind,body)]) out) :
    ∃ t, Typing env e t ∧ LocalTyping env.enums (.mono t::env.locals.map Binding.signature) body out := by
  obtain ⟨src,result,read,arms,low⟩ := expose typed
  cases arms with
  | cons selected arm _ =>
    have shape : _ = [src] := selected
    rw [shape] at arm
    exact ⟨src,read,LocalTyping.subsume arm low⟩

end Yulang.Goal.SingleCase

