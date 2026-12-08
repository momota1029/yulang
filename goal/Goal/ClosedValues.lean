import Goal.IntroCorePrincipal
import Goal.BoundlessLet
import Goal.TypingLayer

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ClosedValues

open Intro TypingLayer

/-- Closed intro terms can be checked independently of the surrounding
mixed scope. A closed abbreviation is independently instantiated on each
read; enclosing computed values and lambda arguments are never generalized. -/
def closedIntro (depth : Nat) : Expr → Bool
  | .var i => i<depth
  | .lit _ => true
  | .lam e => closedIntro (depth+1) e
  | _ => false
termination_by structural e => e

theorem introShape (e : Expr) : ∀ depth, closedIntro depth e = true → IntroPrincipal.IntroForm e := by
  apply Expr.rec (motive_1 := fun e => ∀ d, closedIntro d e = true → IntroPrincipal.IntroForm e)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := e)
  all_goals try (intros; exact True.intro)
  case lam =>
    intro b ih depth h
    exact ih (depth+1) h
  all_goals intros; simp_all [closedIntro]

private def Retarget (e : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (front left right : List Binding),
    closedIntro front.length e = true → ∀ {p : Polarity} {t : Ty Empty p},
    LocalTyping enums (front++left) e t → LocalTyping enums (front++right) e t

theorem retarget (e : Expr) : Retarget e := by
  apply Expr.rec (motive_1 := Retarget) (motive_2 := fun _ => True)
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True) (t := e)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i enums front left right h p t typed
    have lower : i < front.length := by simpa [closedIntro] using h
    exact AliasVariables.relocate typed (by rw [List.getElem?_append_left lower,List.getElem?_append_left lower])
  case lit =>
    intro literal enums front left right _ p t typed
    apply TypingLayer.map typed (front++right) (.lit literal)
    intro q u raw
    cases raw with
    | literal _ => exact LiteralLet.literalTyped enums _ literal
    | other no _ => exact False.elim no
  case lam =>
    intro body ih enums front left right h p t typed
    apply TypingLayer.map typed (front++right) (.lam body)
    intro q u raw
    cases raw with
    | lambda prior =>
      have res := ih enums (.parameter _::front) left right (by
        simpa only [List.length_cons,closedIntro] using h) prior
      exact LocalTyping.lam res
    | other no _ => exact False.elim no
  all_goals simp [Retarget,closedIntro]

theorem closed_transport (enums : List EnumDecl) (e : Expr) (closed : closedIntro 0 e = true)
    (left right : List Binding) {p : Polarity} {t : Ty Empty p}
    (typed : LocalTyping enums left e t) : LocalTyping enums right e t :=
  retarget e enums [] left right closed typed

private def PositiveView (enums : List EnumDecl) (ctx : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer,_ => True
  | .demand,d => closedIntro 0 e = true →
      ∃ t : MonoTy, LocalTyping enums ctx e t ∧ Accepts CastTable.empty t d

theorem demand_from_producer {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    PositiveView enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun old e {_} ty _ => PositiveView enums old e ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> simp [PositiveView,closedIntro]
  case letValue => intro p; cases p <;> simp [PositiveView,closedIntro]
  case letMono => intro p; cases p <;> simp [PositiveView,closedIntro]
  case field => intro p; cases p <;> simp [PositiveView,closedIntro]
  case check =>
    intro ctx e t d read fits _ closed
    exact ⟨t,read,fits⟩

abbrev emptyEnv (env : Env) : Env := ⟨[],env.enums⟩

def encode (env : Env) (e : Expr) : Option Signature :=
  if closedIntro 0 e then (compile (emptyEnv env) e).bind BoundlessLet.fromScheme
  else none

theorem shape (env : Env) (e : Expr) (sig : Signature) (returned : encode env e = some sig) :
    closedIntro 0 e = true ∧ ∃ scheme, compile (emptyEnv env) e = some scheme ∧
      BoundlessLet.fromScheme scheme = some sig := by
  unfold encode at returned
  by_cases closed : closedIntro 0 e = true
  · cases compiled : compile (emptyEnv env) e with
    | none => simp [closed,compiled] at returned
    | some scheme =>
      have rest : BoundlessLet.fromScheme scheme = some sig := by simpa [closed,compiled] using returned
      exact ⟨closed,scheme,rfl,rest⟩
  · simp [closed] at returned

theorem live (env : Env) (rhs : Expr) (sig : Signature) (ctx : List Binding)
    (encoded : encode env rhs = some sig) : ∃ t : MonoTy, LocalTyping env.enums ctx rhs t := by
  obtain ⟨closed,scheme,compiled,_⟩ := shape env rhs sig encoded
  obtain ⟨t,inst⟩ := (compile_returns (emptyEnv env) rhs scheme compiled).1
  have atRoot := (compile_returns (emptyEnv env) rhs scheme compiled).2 t inst
  exact ⟨t,closed_transport env.enums rhs closed [] ctx atRoot⟩

theorem sound (env : Env) (rhs : Expr) (sig : Signature) (ctx : List Binding)
    (encoded : encode env rhs = some sig) (type : MonoTy) (inst : sig.Instance type) :
    LocalTyping env.enums ctx rhs type := by
  obtain ⟨closed,scheme,compiled,read⟩ := shape env rhs sig encoded
  have atRoot := (Intro.compile_returns (emptyEnv env) rhs scheme compiled).2 type
    ((BoundlessLet.same_instances scheme sig read type).mp inst)
  exact closed_transport env.enums rhs closed [] ctx atRoot

theorem covers (env : Env) (rhs : Expr) (sig : Signature) (ctx : List Binding)
    (encoded : encode env rhs = some sig) (type : MonoTy) (typed : LocalTyping env.enums ctx rhs type) :
    ∃ u, sig.Instance u ∧ Subtype u type := by
  obtain ⟨closed,scheme,compiled,read⟩ := shape env rhs sig encoded
  have atRoot : Typing (emptyEnv env) rhs type :=
    closed_transport env.enums rhs closed ctx [] typed
  obtain ⟨found,t,returns,model,below⟩ := IntroPrincipal.compile_principal (emptyEnv env) rhs type
    (introShape rhs 0 closed) atRoot
  have eq := Option.some.inj (compiled.symm.trans returns)
  subst found
  exact ⟨t,(BoundlessLet.same_instances scheme sig read t).mpr model,below⟩

theorem covers_demand (env : Env) (rhs : Expr) (sig : Signature) (ctx : List Binding)
    (encoded : encode env rhs = some sig) (d : Demand) (typed : LocalTyping env.enums ctx rhs d) :
    ∃ u, sig.Instance u ∧ Accepts CastTable.empty u d := by
  have closed := (shape env rhs sig encoded).1
  obtain ⟨t,produced,fits⟩ := demand_from_producer typed closed
  obtain ⟨u,inSig,below⟩ := covers env rhs sig ctx encoded t produced
  exact ⟨u,inSig,below CastTable.empty d fits⟩

end Yulang.Goal.ClosedValues
