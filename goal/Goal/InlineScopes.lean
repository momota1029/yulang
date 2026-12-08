import Goal.InlineGuard
import Goal.ScopeEquiv

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineGuard

open AliasVariables TypingLayer AliasScope

def prepare (arity : Nat) (before after body : Expr) : Expr :=
  if before.isValue = after.isValue then atRoot arity after body else atRoot arity before body

mutual
  def under (arity : Nat) : Expr → Expr
    | .lam body => .lam (under (arity+1) body)
    | .letE rhs body => prepare arity rhs (under arity rhs) (under (arity+1) body)
    | .app fn arg => .app (under arity fn) (under arity arg)
    | .record fields => .record (underFields arity fields)
    | .field source label => .field (under arity source) label
    | .caseE src arms => .caseE (under arity src) (underArms arity arms)
    | rest => rest
  termination_by structural term => term

  def underFields (arity : Nat) : List (Nat × Expr) → List (Nat × Expr)
    | [] => []
    | (label,term)::rest => (label,under arity term)::underFields arity rest
  termination_by structural fields => fields
  def underArms (arity : Nat) : List (Pattern × Expr) → List (Pattern × Expr)
    | [] => []
    | (pat,body)::rest =>
      (pat,under (arity+binderCount pat) body)::underArms arity rest
  termination_by structural arms => arms

end

private def InScope (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ {p : Polarity} (type : Ty Empty p),
      LocalTyping enums ctx source type ↔ LocalTyping enums ctx (under ctx.length source) type

private def InRows (fields : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ (type : RecordTy Empty .producer),
      FieldsTyping enums ctx fields type ↔ FieldsTyping enums ctx (underFields ctx.length fields) type

private def InArms (arms : List (Pattern × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ (input output : MonoTy),
      ArmsTyping enums ctx input arms output ↔ ArmsTyping enums ctx input (underArms ctx.length arms) output

theorem under_patterns (arity : Nat) (arms : List (Pattern × Expr)) :
    (underArms arity arms).map Prod.fst = arms.map Prod.fst := by
  induction arms with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨pat,body⟩
    simp [underArms,ih]

/-- Compare every producer and demand judgment at the original source,
including when only a deeply nested subexpression uses a copied value. -/
theorem under_iff (source : Expr) : InScope source := by
  apply Expr.rec (motive_1 := InScope) (motive_2 := InRows)
    (motive_3 := InArms) (motive_4 := fun p => InScope p.2)
    (motive_5 := fun p => InScope p.2) (t := source)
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
    intro rhs body ihR ihB enums ctx live p type
    let changed := under ctx.length rhs
    let normalized := if rhs.isValue = changed.isValue then changed else rhs
    have sameVal : rhs.isValue = normalized.isValue := by
      by_cases h : rhs.isValue = changed.isValue <;> simp [normalized,h]
    have sameRhs (q : Polarity) (u : Ty Empty q) :
        LocalTyping enums ctx rhs u ↔ LocalTyping enums ctx normalized u := by
      by_cases h : rhs.isValue = changed.isValue
      · simpa [normalized,h,changed] using ihR enums ctx live u
      · simp [normalized,h]
    have shape : under ctx.length (.letE rhs body) =
        atRoot ctx.length normalized (under (ctx.length+1) body) := by
      by_cases h : rhs.isValue = changed.isValue <;> simp [under,prepare,normalized,← show changed = under ctx.length rhs from rfl,h]
    rw [shape]
    refine Iff.trans ?_ (atRoot_iff enums ctx live _ _ type)
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | valueLet v r old =>
        have ready := (sameRhs _ _).mp r
        have adjusted := (ScopeEquiv.retarget_poly sameRhs _).mp old
        exact LocalTyping.letValue (sameVal.symm.trans v) ready
          ((ihB enums (.poly normalized ctx::ctx) (liveCons live ⟨_,BindingTyping.poly ready⟩) _).mp adjusted)
      | monoLet r old =>
        exact LocalTyping.letMono ((sameRhs _ _).mp r)
          ((ihB enums (.mono _::ctx) (liveCons live ⟨_,BindingTyping.mono⟩) _).mp old)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | valueLet v r old =>
        have ready := (sameRhs _ _).mpr r
        have adjusted := (ihB enums (.poly normalized ctx::ctx)
          (liveCons live ⟨_,BindingTyping.poly r⟩) _).mpr old
        exact LocalTyping.letValue (sameVal.trans v) ready ((ScopeEquiv.retarget_poly sameRhs _).mpr adjusted)
      | monoLet r old =>
        exact LocalTyping.letMono ((sameRhs _ _).mpr r)
          ((ihB enums (.mono _::ctx) (liveCons live ⟨_,BindingTyping.mono⟩) _).mpr old)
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
  case caseE =>
    intro src arms sIH aIH enums ctx live p ty
    change LocalTyping enums ctx (.caseE src arms) ty ↔
      LocalTyping enums ctx (.caseE (under ctx.length src) (underArms ctx.length arms)) ty
    have patterns := under_patterns ctx.length arms
    constructor <;> intro typed
    · apply TypingLayer.map typed ctx _
      intro q u raw
      cases raw with
      | caseDirect before inhabited cover all =>
        exact ClosedCase.localTypingWithCover ⟨[],enums⟩ ctx _ _ _ _
          (same_patterns_nonempty patterns inhabited) (ClosedCase.covered_relabel_bodies patterns cover)
          ((sIH enums ctx live _).mp before) ((aIH enums ctx live _ _).mp all)
      | other impossible _ => exact False.elim impossible
    · apply TypingLayer.map typed ctx _
      intro q u raw
      cases raw with
      | caseDirect before inhabited cover all =>
        exact ClosedCase.localTypingWithCover ⟨[],enums⟩ ctx _ _ _ _
          (same_patterns_nonempty patterns.symm inhabited) (ClosedCase.covered_relabel_bodies patterns.symm cover)
          ((sIH enums ctx live _).mpr before) ((aIH enums ctx live _ _).mpr all)
      | other impossible _ => exact False.elim impossible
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
  case nil => intro enums ctx live i t; exact Iff.rfl
  case cons =>
    intro head rest hIH tIH enums ctx live input out
    rcases head with ⟨pat,body⟩
    constructor <;> intro typed
    · cases typed with
      | cons bound first tail =>
        rename_i vals
        have len := matches_length bound
        have result := (hIH enums (vals.map Binding.mono++ctx) (prefixLive enums ctx vals live) _).mp first
        exact ArmsTyping.cons bound (by simpa [List.length_append,len,Nat.add_comm] using result)
          ((tIH enums ctx live _ _).mp tail)
    · change ArmsTyping enums ctx input
        ((pat,under (ctx.length+binderCount pat) body)::underArms ctx.length rest) out at typed
      cases typed with
      | cons bound first tail =>
        rename_i vals
        have len := matches_length bound
        apply ArmsTyping.cons bound _ ((tIH enums ctx live _ _).mpr tail)
        apply (hIH enums (vals.map Binding.mono++ctx) (prefixLive enums ctx vals live) _).mpr
        simpa [List.length_append,len,Nat.add_comm] using first
  case mk => intro _ _ ih; exact ih
  case mk => intro _ _ ih; exact ih

end Yulang.Goal.InlineGuard
