import Goal.InlineCopy
import Goal.CapturedConstant

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineGuard

open AliasVariables TypingLayer FloatComputedArgument InlineCopy

/-- A computed guard checks the unchanged RHS on paths with no uses. The
dummy scope position is kept so unrelated variable indices do not move. -/
def guard (rhs : Expr) : Expr := .app (.lam (.lit .unit)) rhs

theorem guard_type {enums : List EnumDecl} {ctx : List Binding} {rhs : Expr} {t : MonoTy}
    (usable : LocalTyping enums ctx rhs t) : LocalTyping enums ctx (guard rhs) (Ty.unit : MonoTy) :=
  LocalTyping.app (input := .any) (LocalTyping.lam LocalTyping.lit)
    (LocalTyping.check usable (FunctionOrder.acceptsAny _ _))

private def AppArgumentExists (enums : List EnumDecl) (ctx : List Binding) (e : Expr) : Prop :=
  match e with
  | .app _ a => ∃ d : Demand, LocalTyping enums ctx a d
  | _ => True

private theorem app_argument_exists {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    AppArgumentExists enums ctx e := by
  apply LocalTyping.rec (motive_1 := fun ctx e {_} _ _ => AppArgumentExists enums ctx e)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case app => intro ctx f a d t tf ta _ _; exact ⟨d,ta⟩
  case subsume => intro _ _ _ _ _ _ ih; exact ih
  case check => intro _ _ _ _ _ _ ih; exact ih

theorem guard_unpacks {enums : List EnumDecl} {ctx : List Binding} {body : Expr} {t : MonoTy}
    (usable : LocalTyping enums ctx (guard (.lam body)) t) :
    ∃ u : MonoTy, LocalTyping enums ctx (.lam body) u := by
  obtain ⟨d,check⟩ := app_argument_exists usable
  obtain ⟨u,typed,_⟩ := CapturedConstant.negative_origin check
  exact ⟨u,typed⟩

private theorem polyForward (enums : List EnumDecl) (ctx : List Binding) (rhs replacement : Expr)
    (dummy : MonoTy) (live : AllLive enums ctx) (shifted : raise ctx.length rhs = some replacement) :
    ReadsForward enums (.poly rhs ctx::ctx) (.mono dummy::ctx) 0 replacement := by
  intro i p t typed
  cases i with
  | zero =>
    change LocalTyping enums (.mono dummy::ctx) replacement t
    apply TypingLayer.map typed (.mono dummy::ctx) replacement
    intro q u raw
    cases raw with
    | «variable» found inst =>
      simp at found
      subst_vars
      cases inst with
      | poly fromSource => exact (weaken_iff enums ctx (.mono dummy) live rhs replacement shifted u).mp fromSource
    | other impossible _ => exact False.elim impossible
  | succ i => simpa [select] using (relocate (dst := .mono dummy::ctx) (j := i+1) typed rfl)

private theorem monoForward (enums : List EnumDecl) (ctx : List Binding) (rhs replacement : Expr)
    (origin dummy : MonoTy) (lhs : LocalTyping enums ctx rhs origin)
    (live : AllLive enums ctx) (shifted : raise ctx.length rhs = some replacement) :
    ReadsForward enums (.mono origin::ctx) (.mono dummy::ctx) 0 replacement := by
  intro i p t typed
  cases i with
  | zero =>
    change LocalTyping enums (.mono dummy::ctx) replacement t
    apply TypingLayer.map typed (.mono dummy::ctx) replacement
    intro q u raw
    cases raw with
    | «variable» found inst =>
      simp at found
      subst_vars
      cases inst
      exact (weaken_iff enums ctx (.mono dummy) live rhs replacement shifted origin).mp lhs
    | other impossible _ => exact False.elim impossible
  | succ i => simpa [select] using (relocate (dst := .mono dummy::ctx) (j := i+1) typed rfl)

private theorem polyBackward (enums : List EnumDecl) (ctx : List Binding) (rhs replacement : Expr)
    (dummy : MonoTy) (live : AllLive enums ctx) (shifted : raise ctx.length rhs = some replacement) :
    ReadsBackward enums (.poly rhs ctx::ctx) (.mono dummy::ctx) 0 replacement := by
  intro i p t typed
  cases i with
  | zero =>
    change LocalTyping enums (.mono dummy::ctx) replacement t at typed
    exact LocalTyping.var rfl (BindingTyping.poly
      ((weaken_iff enums ctx (.mono dummy) live rhs replacement shifted t).mpr typed))
  | succ i =>
    exact relocate (show LocalTyping enums (.mono dummy::ctx) (.var (i+1)) t by simpa [select] using typed) rfl

/-- Every original derivation (including one using the mono let rule)
can instantiate the copied producer or demand uses. Conversely the
checked guard witnesses the original RHS, and each copy types a read
of that value in its original captured context. -/
theorem exact_scope (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (rhsBody body copy target : Expr) (shifted : raise ctx.length (.lam rhsBody) = some copy)
    (spliced : splice (ctx.length+1) 0 copy body = some target)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.letE (.lam rhsBody) body) t ↔
      LocalTyping enums ctx (.letE (guard (.lam rhsBody)) target) t := by
  constructor
  · intro original
    apply TypingLayer.map original ctx _
    intro q u raw
    cases raw with
    | valueLet val lhs bodyTyped =>
      exact LocalTyping.letMono (guard_type lhs)
        ((transfer body enums _ _ 0 copy target (liveCons live ⟨_,BindingTyping.mono⟩) spliced).1
          (polyForward enums ctx _ copy .unit live shifted) _ _ bodyTyped)
    | monoLet lhs bodyTyped =>
      exact LocalTyping.letMono (guard_type lhs)
        ((transfer body enums _ _ 0 copy target (liveCons live ⟨_,BindingTyping.mono⟩) spliced).1
          (monoForward enums ctx _ copy _ .unit lhs live shifted) _ _ bodyTyped)
    | other impossible _ => exact False.elim impossible
  · intro normalized
    obtain ⟨d,checked,uses⟩ := FloatComputedArgument.mono_parts normalized (show (guard (.lam rhsBody)).isValue = false from rfl)
    obtain ⟨u,liveRhs⟩ := guard_unpacks checked
    exact LocalTyping.letValue rfl liveRhs
      ((transfer body enums _ _ 0 copy target (liveCons live ⟨d,BindingTyping.mono⟩) spliced).2
        (polyBackward enums ctx _ copy d live shifted) _ _ uses)

def atRoot (arity : Nat) (rhs body : Expr) : Expr :=
  match rhs with
  | .lam term =>
    match raise arity rhs with
    | none => .letE rhs body
    | some copy =>
      match splice (arity+1) 0 copy body with
      | none => .letE rhs body
      | some lowered => .letE (guard (.lam term)) lowered
  | _ => .letE rhs body

theorem atRoot_iff (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (rhs body : Expr) {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.letE rhs body) t ↔
      LocalTyping enums ctx (atRoot ctx.length rhs body) t := by
  cases rhs <;> try exact Iff.rfl
  case lam term =>
    cases shifted : raise ctx.length (.lam term) with
    | none => simp [atRoot,shifted]
    | some copy =>
      cases spliced : splice (ctx.length+1) 0 copy body with
      | none => simp [atRoot,shifted,spliced]
      | some lowered =>
        simpa only [atRoot,shifted,spliced] using exact_scope enums ctx live term body copy lowered shifted spliced t

end Yulang.Goal.InlineGuard
