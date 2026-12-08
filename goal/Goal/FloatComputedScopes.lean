import Goal.FloatComputedArgument

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FloatComputedArgument

open AliasVariables TypingLayer AliasScope

mutual
  def under (arity : Nat) : Expr → Expr
    | .lam body => .lam (under (arity+1) body)
    | .letE rhs body =>
      .letE (if rhs.isValue then rhs else under arity rhs) (under (arity+1) body)
    | .app fn arg => commute arity (under arity fn) (under arity arg)
    | .record fields => .record (underFields arity fields)
    | .field source label => commuteField label (under arity source)
    | .caseE src arms => .caseE (under arity src) (underArms arity arms)
    | rest => rest
  termination_by structural term => term

  def underFields (arity : Nat) : List (Nat × Expr) → List (Nat × Expr)
    | [] => []
    | (label,term)::rest => (label,under arity term)::underFields arity rest
  termination_by structural fields => fields

  def underArms (arity : Nat) : List (Pattern × Expr) → List (Pattern × Expr)
    | [] => []
    | (pat,term)::rest =>
      (pat,under (arity+binderCount pat) term)::underArms arity rest
  termination_by structural arms => arms
end

private theorem commute_is_computed (arity : Nat) (fn arg : Expr) :
    (commute arity fn arg).isValue = false := by
  cases arg <;> try rfl
  simp only [commute]
  split <;> rfl

private theorem commute_field_is_computed (label : Nat) (source : Expr) :
    (commuteField label source).isValue = false := by cases source <;> rfl

/-- Floating does not turn an application or its surrounding computed let
into a syntactic value. The recursive RHS step checks this exact boundary. -/
theorem under_value_class (arity : Nat) (term : Expr) :
    (under arity term).isValue = term.isValue := by
  apply Expr.rec
    (motive_1 := fun e => (under arity e).isValue = e.isValue)
    (motive_2 := fun fs => (Expr.record (underFields arity fs)).isValue = (Expr.record fs).isValue)
    (motive_3 := fun _ => True)
    (motive_4 := fun field => (under arity field.2).isValue = field.2.isValue)
    (motive_5 := fun _ => True) (t := term)
  all_goals try (intros; rfl)
  all_goals try (intros; exact True.intro)
  case app => intro f a _ _; exact commute_is_computed arity _ _
  case field => intro source label _; exact commute_field_is_computed label (under arity source)
  case record => intro fields ih; exact ih
  case cons =>
    intro head tail h t
    rcases head with ⟨label,value⟩
    change ((under arity value).isValue && (Expr.record (underFields arity tail)).isValue) =
      (value.isValue && (Expr.record tail).isValue)
    rw [h,t]
  case mk => intro _ _ ih; exact ih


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

/-- Compare all declarative types, including demand judgments. In particular
a floated argument retaining an enclosing lambda input is not approximated
by a narrower producer-only read. -/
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
    intro rhs body rhsIH ih enums ctx live p type
    by_cases value : rhs.isValue = true
    · change LocalTyping enums ctx (.letE rhs body) type ↔
        LocalTyping enums ctx (.letE
          (if rhs.isValue then rhs else under ctx.length rhs) (under (ctx.length+1) body)) type
      simp only [value,ite_true]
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
    · have computed : rhs.isValue = false := by cases h : rhs.isValue <;> simp_all
      have retains : (under ctx.length rhs).isValue = false :=
        (under_value_class ctx.length rhs).trans computed
      change LocalTyping enums ctx (.letE rhs body) type ↔
        LocalTyping enums ctx (.letE
          (if rhs.isValue then rhs else under ctx.length rhs) (under (ctx.length+1) body)) type
      simp only [value]
      constructor <;> intro typed
      · obtain ⟨t,first,rest⟩ := mono_parts typed computed
        exact LocalTyping.letMono ((rhsIH enums ctx live t).mp first)
          ((ih enums (.mono t::ctx) (liveCons live ⟨t,BindingTyping.mono⟩) _).mp rest)
      · obtain ⟨t,first,rest⟩ := mono_parts typed retains
        exact LocalTyping.letMono ((rhsIH enums ctx live t).mpr first)
          ((ih enums (.mono t::ctx) (liveCons live ⟨t,BindingTyping.mono⟩) _).mpr rest)
  case app =>
    intro fn arg fIH aIH enums ctx live p type
    change LocalTyping enums ctx (.app fn arg) type ↔
      LocalTyping enums ctx (commute ctx.length (under ctx.length fn) (under ctx.length arg)) type
    refine Iff.trans ?_ (commute_iff enums ctx live _ _ type)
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
    change LocalTyping enums ctx (.field source label) type ↔
      LocalTyping enums ctx (commuteField label (under ctx.length source)) type
    refine Iff.trans ?_ (commute_field_iff enums ctx _ label type)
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
  case mk => intro _ _ ih; exact ih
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

end Yulang.Goal.FloatComputedArgument
