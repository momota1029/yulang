import Goal.AliasBackward

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FloatComputedArgument

open AliasScope AliasVariables TypingLayer

abbrev shiftPositions (arity : Nat) : List Nat :=
  (identity arity).map Nat.succ

theorem shift_selected {arity i j : Nat} (picked : (shiftPositions arity)[i]? = some j) :
    j = i+1 := by
  cases before : (identity arity)[i]? with
  | none => simp [shiftPositions,List.getElem?_map,before] at picked
  | some k =>
    have old := identity_same before
    subst k
    simpa [shiftPositions,List.getElem?_map,before,eq_comm] using picked

private theorem shiftForwards (enums : List EnumDecl) (ctx : List Binding) (head : Binding) :
    Forwards enums ctx (head::ctx) (shiftPositions ctx.length) := by
  intro i j p t found typed
  rw [shift_selected found]
  exact relocate typed rfl

private theorem shiftBackwards (enums : List EnumDecl) (ctx : List Binding) (head : Binding) :
    Backwards enums ctx (head::ctx) (shiftPositions ctx.length) := by
  intro i j p t found typed
  rw [shift_selected found] at typed
  exact relocate typed rfl

theorem weaken_iff (enums : List EnumDecl) (ctx : List Binding) (head : Binding)
    (live : AllLive enums ctx) (source target : Expr)
    (done : erase (shiftPositions ctx.length) source = some target)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx source t ↔ LocalTyping enums (head::ctx) target t :=
  ⟨forward source enums ctx (head::ctx) _ target done (shiftForwards enums ctx head),
    backward source enums ctx (head::ctx) _ target done (by simp [identityLength]) live
      (shiftBackwards enums ctx head)⟩

private def MonoParts (enums : List EnumDecl) (ctx : List Binding) (term : Expr)
    {p : Polarity} (type : Ty Empty p) : Prop :=
  match term with
  | .letE rhs body => rhs.isValue = false →
      ∃ t : MonoTy, LocalTyping enums ctx rhs t ∧ LocalTyping enums (.mono t::ctx) body type
  | _ => True

theorem mono_parts {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) : MonoParts enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun ctx term {_} type _ => MonoParts enums ctx term type)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case letValue =>
    intro p ctx rhs r body out premise _ _ _ _ absent
    cases premise.symm.trans absent
  case letMono =>
    intro p ctx rhs r body out first last _ _ absent
    exact ⟨r,first,last⟩
  case subsume =>
    intro ctx e t u _ below ih
    cases e <;> try exact True.intro
    intro computed
    obtain ⟨r,rhs,body⟩ := ih computed
    exact ⟨r,rhs,LocalTyping.subsume body below⟩
  case check =>
    intro ctx e t d _ need ih
    cases e <;> try exact True.intro
    intro computed
    obtain ⟨r,rhs,body⟩ := ih computed
    exact ⟨r,rhs,LocalTyping.check body need⟩

private inductive LetReadback (enums : List EnumDecl) (ctx : List Binding) (rhs body : Expr)
    {p : Polarity} (out : Ty Empty p) : Prop where
  | mono {value : MonoTy} : LocalTyping enums ctx rhs value →
      LocalTyping enums (.mono value::ctx) body out → LetReadback enums ctx rhs body out
  | poly {value : MonoTy} : rhs.isValue = true → LocalTyping enums ctx rhs value →
      LocalTyping enums (.poly rhs ctx::ctx) body out → LetReadback enums ctx rhs body out

private def GeneralParts (enums : List EnumDecl) (ctx : List Binding) (term : Expr)
    {p : Polarity} (type : Ty Empty p) : Prop :=
  match term with
  | .letE rhs body => LetReadback enums ctx rhs body type
  | _ => True

private theorem let_parts {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) : GeneralParts enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun ctx term {_} type _ => GeneralParts enums ctx term type)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case letValue =>
    intro _ _ _ _ _ _ fixed rhs body _ _
    exact LetReadback.poly fixed rhs body
  case letMono =>
    intro _ _ _ _ _ _ rhs body _ _
    exact LetReadback.mono rhs body
  case subsume =>
    intro ctx e t u _ below ih
    cases e <;> try exact True.intro
    cases ih with
    | mono rhs body => exact LetReadback.mono rhs (LocalTyping.subsume body below)
    | poly fixed rhs body => exact LetReadback.poly fixed rhs (LocalTyping.subsume body below)
  case check =>
    intro ctx e t d _ need ih
    cases e <;> try exact True.intro
    cases ih with
    | mono rhs body => exact LetReadback.mono rhs (LocalTyping.check body need)
    | poly fixed rhs body => exact LetReadback.poly fixed rhs (LocalTyping.check body need)

/-- Move a leading chain of argument lets. This is an inference rewrite,
not a rule about evaluation order. Every RHS stays in its original
scope and the original value/mono typing choice is preserved. -/
def commute (arity : Nat) (fn : Expr) : Expr → Expr
  | .letE rhs body =>
    match erase (shiftPositions arity) fn with
    | none => .app fn (.letE rhs body)
    | some raised => .letE rhs (commute (arity+1) raised body)
  | arg => .app fn arg
termination_by structural arg => arg

theorem commute_iff (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (fn arg : Expr) {p : Polarity} (type : Ty Empty p) :
    LocalTyping enums ctx (.app fn arg) type ↔
      LocalTyping enums ctx (commute ctx.length fn arg) type := by
  cases arg <;> try exact Iff.rfl
  case letE rhs body =>
    cases normal : erase (shiftPositions ctx.length) fn with
    | none => simp [commute,normal]
    | some raised =>
      simp only [commute,normal]
      constructor
      · intro before
        apply TypingLayer.map before ctx (.letE rhs (commute (ctx.length+1) raised body))
        intro q t raw
        cases raw with
        | applyE callable checked =>
          cases let_parts checked with
          | mono source inner =>
            rename_i ty
            let b : Binding := .mono ty
            have child := liveCons live ⟨ty,BindingTyping.mono⟩
            have shifted := (weaken_iff enums ctx b live fn raised normal _).mp callable
            have lifted := (commute_iff enums (b::ctx) child raised body _).mp (LocalTyping.app shifted inner)
            exact LocalTyping.letMono source lifted
          | poly fixed source inner =>
            let b : Binding := .poly rhs ctx
            have child := liveCons live ⟨_,BindingTyping.poly source⟩
            have shifted := (weaken_iff enums ctx b live fn raised normal _).mp callable
            have lifted := (commute_iff enums (b::ctx) child raised body _).mp (LocalTyping.app shifted inner)
            exact LocalTyping.letValue fixed source lifted
        | other impossible _ => exact False.elim impossible
      · intro after
        cases let_parts after with
        | mono source inner =>
          rename_i ty
          let b : Binding := .mono ty
          have child := liveCons live ⟨ty,BindingTyping.mono⟩
          have before := (commute_iff enums (b::ctx) child raised body type).mpr inner
          apply TypingLayer.map before ctx (.app fn (.letE rhs body))
          intro q t raw
          cases raw with
          | applyE callable checked =>
            exact LocalTyping.app ((weaken_iff enums ctx b live fn raised normal _).mpr callable)
              (LocalTyping.letMono source checked)
          | other impossible _ => exact False.elim impossible
        | poly fixed source inner =>
          let b : Binding := .poly rhs ctx
          have child := liveCons live ⟨_,BindingTyping.poly source⟩
          have before := (commute_iff enums (b::ctx) child raised body type).mpr inner
          apply TypingLayer.map before ctx (.app fn (.letE rhs body))
          intro q t raw
          cases raw with
          | applyE callable checked =>
            exact LocalTyping.app ((weaken_iff enums ctx b live fn raised normal _).mpr callable)
              (LocalTyping.letValue fixed source checked)
          | other impossible _ => exact False.elim impossible
termination_by structural arg

/-- A field of a leading let retains the same binder and the same label.
Putting the let first exposes a later application demand rooted in an
outer lambda, rather than forcing a producer-only read of that argument. -/
def commuteField (label : Nat) : Expr → Expr
  | .letE rhs body => .letE rhs (commuteField label body)
  | source => .field source label
termination_by structural src => src

theorem commute_field_iff (enums : List EnumDecl) (ctx : List Binding)
    (source : Expr) (label : Nat) {p : Polarity} (type : Ty Empty p) :
    LocalTyping enums ctx (.field source label) type ↔
      LocalTyping enums ctx (commuteField label source) type := by
  cases source <;> try exact Iff.rfl
  case letE rhs body =>
    change LocalTyping enums ctx (.field (.letE rhs body) label) type ↔
      LocalTyping enums ctx (.letE rhs (commuteField label body)) type
    constructor
    · intro before
      apply TypingLayer.map before ctx _
      intro q t raw
      cases raw with
      | fieldE recv =>
        cases let_parts recv with
        | mono rhsTyping receiver =>
          exact LocalTyping.letMono rhsTyping
            ((commute_field_iff enums _ body label _).mp (LocalTyping.field receiver))
        | poly fixed rhsTyping receiver =>
          exact LocalTyping.letValue fixed rhsTyping
            ((commute_field_iff enums _ body label _).mp (LocalTyping.field receiver))
      | other impossible _ => exact False.elim impossible
    · intro after
      cases let_parts after with
      | mono rhsTyping rest =>
        have before := (commute_field_iff enums _ body label type).mpr rest
        apply TypingLayer.map before ctx _
        intro q t raw
        cases raw with
        | fieldE receiver => exact LocalTyping.field (LocalTyping.letMono rhsTyping receiver)
        | other impossible _ => exact False.elim impossible
      | poly fixed rhsTyping rest =>
        have before := (commute_field_iff enums _ body label type).mpr rest
        apply TypingLayer.map before ctx _
        intro q t raw
        cases raw with
        | fieldE receiver => exact LocalTyping.field (LocalTyping.letValue fixed rhsTyping receiver)
        | other impossible _ => exact False.elim impossible
termination_by structural source

end Yulang.Goal.FloatComputedArgument
