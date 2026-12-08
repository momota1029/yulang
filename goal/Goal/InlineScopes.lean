import Goal.InlineGuard

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineGuard

open AliasVariables TypingLayer

mutual
  def under (arity : Nat) : Expr → Expr
    | .lam body => .lam (under (arity+1) body)
    | .letE rhs body => atRoot arity rhs (under (arity+1) body)
    | .app fn arg => .app (under arity fn) (under arity arg)
    | .record fields => .record (underFields arity fields)
    | .field source label => .field (under arity source) label
    | rest => rest
  termination_by structural term => term

  def underFields (arity : Nat) : List (Nat × Expr) → List (Nat × Expr)
    | [] => []
    | (label,term)::rest => (label,under arity term)::underFields arity rest
  termination_by structural fields => fields
end

private def InScope (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ {p : Polarity} (type : Ty Empty p),
      LocalTyping enums ctx source type ↔ LocalTyping enums ctx (under ctx.length source) type

private def InRows (fields : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ (type : RecordTy Empty .producer),
      FieldsTyping enums ctx fields type ↔ FieldsTyping enums ctx (underFields ctx.length fields) type

/-- Compare every producer and demand judgment at the original source,
including when only a deeply nested subexpression uses a copied value. -/
theorem under_iff (source : Expr) : InScope source := by
  apply Expr.rec (motive_1 := InScope) (motive_2 := InRows)
    (motive_3 := fun _ => True) (motive_4 := fun p => InScope p.2)
    (motive_5 := fun _ => True) (t := source)
  all_goals try (intros; exact True.intro)
  case var => intro _ _ _ _ _ _; exact Iff.rfl
  case lit => intro _ _ _ _ _ _; exact Iff.rfl
  case lam =>
    intro body ih enums ctx live p type
    have forward : LocalTyping enums ctx (.lam body) type →
        LocalTyping enums ctx (.lam (under (ctx.length+1) body)) type := by
      intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | lambda old =>
        apply LocalTyping.lam
        exact (ih enums (.parameter _::ctx) (liveCons live (parameterLives enums _)) _).mp old
      | other impossible _ => exact False.elim impossible
    have backwards : LocalTyping enums ctx (.lam (under (ctx.length+1) body)) type →
        LocalTyping enums ctx (.lam body) type := by
      intro normalized
      apply TypingLayer.map normalized ctx _
      intro q t raw
      cases raw with
      | lambda old =>
        apply LocalTyping.lam
        exact (ih enums (.parameter _::ctx) (liveCons live (parameterLives enums _)) _).mpr old
      | other impossible _ => exact False.elim impossible
    exact ⟨forward,backwards⟩
  case letE =>
    intro rhs body _ ih enums ctx live p type
    change LocalTyping enums ctx (.letE rhs body) type ↔
      LocalTyping enums ctx (atRoot ctx.length rhs (under (ctx.length+1) body)) type
    refine Iff.trans ?_ (atRoot_iff enums ctx live _ _ type)
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | valueLet v r old =>
        exact LocalTyping.letValue v r
          ((ih enums (.poly rhs ctx::ctx) (liveCons live ⟨_,BindingTyping.poly r⟩) _).mp old)
      | monoLet r old =>
        exact LocalTyping.letMono r
          ((ih enums (.mono _::ctx) (liveCons live ⟨_,BindingTyping.mono⟩) _).mp old)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      change LocalTyping enums ctx (.letE rhs (under (ctx.length+1) body)) type at transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | valueLet v r old =>
        exact LocalTyping.letValue v r
          ((ih enums (.poly rhs ctx::ctx) (liveCons live ⟨_,BindingTyping.poly r⟩) _).mpr old)
      | monoLet r old =>
        exact LocalTyping.letMono r
          ((ih enums (.mono _::ctx) (liveCons live ⟨_,BindingTyping.mono⟩) _).mpr old)
      | other impossible _ => exact False.elim impossible
  case app =>
    intro fn arg fIH aIH enums ctx live p type
    change LocalTyping enums ctx (.app fn arg) type ↔
      LocalTyping enums ctx (.app (under ctx.length fn) (under ctx.length arg)) type
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | applyE callable checked =>
        exact LocalTyping.app ((fIH enums ctx live _).mp callable) ((aIH enums ctx live _).mp checked)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | applyE callable checked =>
        exact LocalTyping.app ((fIH enums ctx live _).mpr callable) ((aIH enums ctx live _).mpr checked)
      | other impossible _ => exact False.elim impossible
  case field =>
    intro source label ih enums ctx live p type
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | fieldE r => exact LocalTyping.field ((ih enums ctx live _).mp r)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      change LocalTyping enums ctx (.field (under ctx.length source) label) type at transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | fieldE r => exact LocalTyping.field ((ih enums ctx live _).mpr r)
      | other impossible _ => exact False.elim impossible
  case record =>
    intro fields ih enums ctx live p type
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | recordE rows => exact LocalTyping.record ((ih enums ctx live _).mp rows)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      change LocalTyping enums ctx (.record (underFields ctx.length fields)) type at transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | recordE rows => exact LocalTyping.record ((ih enums ctx live _).mpr rows)
      | other impossible _ => exact False.elim impossible
  case ctor => intro _ _ _ _ _ _ _; exact Iff.rfl
  case caseE => intro _ _ _ _ _ _ _ _ _; exact Iff.rfl
  case nil => intro _ _ _ _; exact Iff.rfl
  case cons =>
    intro head tail ihHead ihTail enums ctx live row
    rcases head with ⟨label,term⟩
    constructor
    · intro typed
      cases typed with
      | cons first rest =>
        exact FieldsTyping.cons ((ihHead enums ctx live _).mp first)
          ((ihTail enums ctx live _).mp rest)
    · intro typed
      change FieldsTyping enums ctx ((label,under ctx.length term)::underFields ctx.length tail) row at typed
      cases typed with
      | cons first rest =>
        exact FieldsTyping.cons ((ihHead enums ctx live _).mpr first)
          ((ihTail enums ctx live _).mpr rest)
  case mk => intro _ _ ih; exact ih

end Yulang.Goal.InlineGuard
