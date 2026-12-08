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

/-- Only a computed argument binder is moved. This is for type inference,
not a rule about evaluation order; the original expression is never changed
in the declarative judgment. Its RHS is still checked. -/
def commute (arity : Nat) (fn : Expr) : Expr → Expr
  | .letE rhs body =>
    if rhs.isValue then .app fn (.letE rhs body)
    else match erase (shiftPositions arity) fn with
      | none => .app fn (.letE rhs body)
      | some raised => .letE rhs (.app raised body)
  | arg => .app fn arg

theorem commute_iff (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (fn arg : Expr) {p : Polarity} (type : Ty Empty p) :
    LocalTyping enums ctx (.app fn arg) type ↔
      LocalTyping enums ctx (commute ctx.length fn arg) type := by
  cases arg <;> try exact Iff.rfl
  case letE rhs body =>
    by_cases value : rhs.isValue = true
    · simp [commute,value]
    · have computed : rhs.isValue = false := by cases h : rhs.isValue <;> simp_all
      cases normal : erase (shiftPositions ctx.length) fn with
      | none => simp [commute,value,normal]
      | some raised =>
        simp only [commute,value,normal]
        constructor
        · intro before
          apply TypingLayer.map before ctx (.letE rhs (.app raised body))
          intro q t raw
          cases raw with
          | applyE callable checked =>
            obtain ⟨r,source,inner⟩ := mono_parts checked computed
            exact LocalTyping.letMono source
              (LocalTyping.app ((weaken_iff enums ctx (.mono r) live fn raised normal _).mp callable) inner)
          | other impossible _ => exact False.elim impossible
        · intro after
          obtain ⟨r,source,inner⟩ := mono_parts after computed
          apply TypingLayer.map inner ctx (.app fn (.letE rhs body))
          intro q t raw
          cases raw with
          | applyE callable checked =>
            exact LocalTyping.app ((weaken_iff enums ctx (.mono r) live fn raised normal _).mpr callable)
              (LocalTyping.letMono source checked)
          | other impossible _ => exact False.elim impossible

end Yulang.Goal.FloatComputedArgument
