import Goal.InlineCopy
import Goal.FunctionOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineGuard

open AliasVariables TypingLayer FloatComputedArgument InlineCopy

/-- A computed guard checks the unchanged RHS on paths with no uses. The
dummy scope position is kept so unrelated variable indices do not move. -/
def guard (rhs : Expr) : Expr := .app (.lam (.lit .unit)) (.record [(0,rhs)])

theorem guard_type {enums : List EnumDecl} {ctx : List Binding} {rhs : Expr} {t : MonoTy}
    (usable : LocalTyping enums ctx rhs t) : LocalTyping enums ctx (guard rhs) (Ty.unit : MonoTy) :=
  LocalTyping.app (input := .any) (LocalTyping.lam LocalTyping.lit)
    (LocalTyping.check (LocalTyping.record (.cons usable .nil)) (FunctionOrder.acceptsAny _ _))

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

private def RecordExists (enums : List EnumDecl) (ctx : List Binding) (e : Expr) : Prop :=
  match e with
  | .record rows => ∃ row, FieldsTyping enums ctx rows row
  | _ => True

private theorem record_exists {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    RecordExists enums ctx e := by
  apply LocalTyping.rec (motive_1 := fun ctx e {_} _ _ => RecordExists enums ctx e)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case record => intro ctx fs row typed _; exact ⟨row,typed⟩
  case subsume => intro _ _ _ _ _ _ ih; exact ih
  case check => intro _ _ _ _ _ _ ih; exact ih

theorem guard_unpacks {enums : List EnumDecl} {ctx : List Binding} {rhs : Expr} {t : MonoTy}
    (usable : LocalTyping enums ctx (guard rhs) t) :
    ∃ u : MonoTy, LocalTyping enums ctx rhs u := by
  obtain ⟨d,check⟩ := app_argument_exists usable
  obtain ⟨row,typed⟩ := record_exists check
  cases typed with
  | cons t _ => exact ⟨_,t⟩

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
  | succ i => simpa [select,selectMode,remainingIndex] using (relocate (dst := .mono dummy::ctx) (j := i+1) typed rfl)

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
  | succ i => simpa [select,selectMode,remainingIndex] using (relocate (dst := .mono dummy::ctx) (j := i+1) typed rfl)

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
    exact relocate (show LocalTyping enums (.mono dummy::ctx) (.var (i+1)) t by simpa [select,selectMode,remainingIndex] using typed) rfl

/-- Every original derivation (including one using the mono let rule)
can instantiate the copied producer or demand uses. Conversely the
checked guard witnesses the original RHS, and each copy types a read
of that value in its original captured context. -/
theorem exact_scope (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (rhs body copy target : Expr) (value : rhs.isValue = true)
    (shifted : raise ctx.length rhs = some copy)
    (spliced : splice (ctx.length+1) 0 copy body = some target)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.letE rhs body) t ↔
      LocalTyping enums ctx (.letE (guard rhs) target) t := by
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
    obtain ⟨d,checked,uses⟩ := FloatComputedArgument.mono_parts normalized (show (guard rhs).isValue = false from rfl)
    obtain ⟨u,liveRhs⟩ := guard_unpacks checked
    exact LocalTyping.letValue value liveRhs
      ((transfer body enums _ _ 0 copy target (liveCons live ⟨d,BindingTyping.mono⟩) spliced).2
        (polyBackward enums ctx _ copy d live shifted) _ _ uses)

def atRoot (arity : Nat) (rhs body : Expr) : Expr :=
  if rhs.isValue then
    match raise arity rhs with
    | none => .letE rhs body
    | some copy =>
      match splice (arity+1) 0 copy body with
      | none => .letE rhs body
      | some lowered => .letE (guard rhs) lowered
  else .letE rhs body

theorem atRoot_iff (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (rhs body : Expr) {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.letE rhs body) t ↔
      LocalTyping enums ctx (atRoot ctx.length rhs body) t := by
  by_cases value : rhs.isValue = true
  · cases shifted : raise ctx.length rhs with
    | none => simp [atRoot,value,shifted]
    | some copy =>
      cases spliced : splice (ctx.length+1) 0 copy body with
      | none => simp [atRoot,value,shifted,spliced]
      | some lowered =>
        simpa only [atRoot,value,ite_true,shifted,spliced] using
          exact_scope enums ctx live rhs body copy lowered value shifted spliced t
  · simp [atRoot,value]


open AliasScope

/- Free syntactic reads of one binder, taking written pattern binders
into account. Neither control-flow reachability nor type inference is used. -/
mutual
  def usesSlot (i : Nat) : Expr → Bool
    | .var j => i == j
    | .lam e => usesSlot (i+1) e
    | .letE r b => usesSlot i r || usesSlot (i+1) b
    | .app f a => usesSlot i f || usesSlot i a
    | .field e _ => usesSlot i e
    | .record rs => usesSlotRows i rs
    | .caseE e as => usesSlot i e || usesSlotArms i as
    | _ => false
  termination_by structural e => e
  def usesSlotRows (i : Nat) : List (Nat × Expr) → Bool
    | [] => false
    | (_,e)::rs => usesSlot i e || usesSlotRows i rs
  termination_by structural rs => rs
  def usesSlotArms (i : Nat) : List (Pattern × Expr) → Bool
    | [] => false
    | (pat,e)::as => usesSlot (i+binderCount pat) e || usesSlotArms i as
  termination_by structural as => as
end

private def ReadIn (enums : List EnumDecl) (ctx : List Binding) (uses : Nat → Bool) : Prop :=
  ∀ i b, ctx[i]? = some b → uses i = true →
    ∃ p, ∃ ty : Ty Empty p, BindingTyping enums b ty

/-- All written subexpressions are checked by the fixed rules. Hence a
syntactic use of a given lexical binder witnesses a binding judgment,
even where the use occurs only in a demand position. -/
theorem reads_of_use {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    ReadIn enums ctx (fun i => usesSlot i e) := by
  apply LocalTyping.rec
    (motive_1 := fun ctx e {_} _ _ => ReadIn enums ctx (fun i => usesSlot i e))
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun ctx rows _ _ => ReadIn enums ctx (fun i => usesSlotRows i rows))
    (motive_4 := fun ctx _ arms _ _ => ReadIn enums ctx (fun i => usesSlotArms i arms))
    (t := typed)
  case var =>
    intro p ctx index actual type found member _ i b lookup use
    have hi : i=index := by simpa [usesSlot] using use
    subst i
    have same := Option.some.inj (found.symm.trans lookup)
    subst b
    exact ⟨p,type,member⟩
  case lit =>
    intro _ _ _ _ _ bad
    simp [usesSlot] at bad
  case lam =>
    intro _ _ _ _ _ ih i b lookup use
    exact ih (i+1) b (by simpa using lookup) (by simpa [usesSlot] using use)
  case app =>
    intro _ _ _ _ _ _ _ left right i b lookup use
    rcases Bool.or_eq_true_iff.mp (show (_ || _) = true from use) with f | a
    · exact left i b lookup f
    · exact right i b lookup a
  case letValue =>
    intro _ _ _ _ _ _ _ _ _ left right i b lookup use
    rcases Bool.or_eq_true_iff.mp (show (_ || _) = true from use) with l | r
    · exact left i b lookup l
    · exact right (i+1) b (by simpa using lookup) r
  case letMono =>
    intro _ _ _ _ _ _ _ _ left right i b lookup use
    rcases Bool.or_eq_true_iff.mp (show (_ || _) = true from use) with l | r
    · exact left i b lookup l
    · exact right (i+1) b (by simpa using lookup) r
  case record =>
    intro _ _ _ _ ih i b lookup use
    exact ih i b lookup (by simpa [usesSlot] using use)
  case field =>
    intro _ _ _ _ _ _ ih i b lookup use
    exact ih i b lookup (by simpa [usesSlot] using use)
  case ctor =>
    intro _ _ _ _ _ _ _ _ _ _ bad
    simp [usesSlot] at bad
  case caseE =>
    intro _ _ _ _ _ _ _ _ _ left right i b lookup use
    rcases Bool.or_eq_true_iff.mp (show (_ || _) = true from use) with l | r
    · exact left i b lookup l
    · exact right i b lookup r
  case subsume => intro _ _ _ _ _ _ ih; exact ih
  case check => intro _ _ _ _ _ _ ih; exact ih
  case mono => intros; exact True.intro
  case parameter => intros; exact True.intro
  case signature => intros; exact True.intro
  case poly => intros; exact True.intro
  case nil =>
    intro _ _ _ _ bad
    simp [usesSlotRows] at bad
  case cons =>
    intro _ _ _ _ _ _ _ _ here more i b lookup use
    rcases Bool.or_eq_true_iff.mp (show (_ || _) = true from use) with l | r
    · exact here i b lookup l
    · exact more i b lookup r
  case nil =>
    intro _ _ _ _ _ _ bad
    simp [usesSlotArms] at bad
  case cons =>
    intro ctx _ pat vals _ _ _ binds _ _ here more i b lookup use
    rcases Bool.or_eq_true_iff.mp (show (_ || _) = true from use) with l | r
    · have count := matches_length binds
      have atIndex : (vals.map Binding.mono ++ ctx)[i+binderCount pat]? = some b := by
        rw [List.getElem?_append_right (by simp; omega)]
        simpa [count] using lookup
      exact here (i+binderCount pat) b atIndex l
    · exact more i b lookup r

/-- A written value checked against a demand has a producer in a live
scope. The variable case may need the separate liveness hypothesis. -/
theorem value_has_producer {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    AllLive enums ctx → e.isValue = true → ∃ u : MonoTy, LocalTyping enums ctx e u := by
  cases typed with
  | var lookup _ =>
    intro lives _
    exact lives _ ((List.getElem?_eq_some_iff.mp lookup).choose)
  | lit => intros; exact ⟨_,LocalTyping.lit⟩
  | lam body => intros; exact ⟨_,LocalTyping.lam body⟩
  | app => intro _ bad; cases bad
  | letValue => intro _ bad; cases bad
  | letMono => intro _ bad; cases bad
  | record rows => intros; exact ⟨_,LocalTyping.record rows⟩
  | field => intro _ bad; cases bad
  | ctor decl arg => intros; exact ⟨_,LocalTyping.ctor decl arg⟩
  | caseE => intro _ bad; cases bad
  | subsume t0 _ => intros; exact ⟨_,t0⟩
  | check t0 _ => intros; exact ⟨_,t0⟩

private theorem dropPolyForward (enums : List EnumDecl) (ctx : List Binding) (rhs : Expr) :
    ModeForward true enums (.poly rhs ctx::ctx) ctx 0 rhs := by
  intro i p t typed
  cases i with
  | zero =>
    change LocalTyping enums ctx rhs t
    apply TypingLayer.map typed ctx rhs
    intro q u raw
    cases raw with
    | «variable» found inst =>
      simp at found
      subst_vars
      cases inst with
      | poly fromSource => exact fromSource
    | other impossible _ => exact False.elim impossible
  | succ i =>
    have relocated := AliasVariables.relocate (dst := ctx) (j := i) typed rfl
    simpa [selectMode,remainingIndex,show 0 < i+1 by omega] using relocated

private theorem dropMonoForward (enums : List EnumDecl) (ctx : List Binding)
    (rhs : Expr) (u : MonoTy) (lhs : LocalTyping enums ctx rhs u) :
    ModeForward true enums (.mono u::ctx) ctx 0 rhs := by
  intro i p t typed
  cases i with
  | zero =>
    change LocalTyping enums ctx rhs t
    apply TypingLayer.map typed ctx rhs
    intro q v raw
    cases raw with
    | «variable» found inst =>
      simp at found
      subst_vars
      cases inst
      exact lhs
    | other impossible _ => exact False.elim impossible
  | succ i =>
    have relocated := AliasVariables.relocate (dst := ctx) (j := i) typed rfl
    simpa [selectMode,remainingIndex,show 0 < i+1 by omega] using relocated

private theorem dropPolyBackward (enums : List EnumDecl) (ctx : List Binding) (rhs : Expr) :
    ModeBackward true enums (.poly rhs ctx::ctx) ctx 0 rhs := by
  intro i p t typed
  cases i with
  | zero =>
    change LocalTyping enums ctx rhs t at typed
    exact LocalTyping.var rfl (BindingTyping.poly typed)
  | succ i =>
    exact AliasVariables.relocate
      (show LocalTyping enums ctx (.var i) t from by simpa [selectMode,remainingIndex] using typed) rfl

/-- If the value is read at least once, a successful exact substitution
does not need a second copy to serve as a liveness guard. Dropping the
binder also resets the de Bruijn indices of all surviving references. -/
theorem exact_drop_used_value (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (rhs body target : Expr) (value : rhs.isValue = true) (used : usesSlot 0 body = true)
    (spliced : spliceMode true ctx.length 0 rhs body = some target)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.letE rhs body) t ↔ LocalTyping enums ctx target t := by
  constructor
  · intro original
    apply TypingLayer.map original ctx target
    intro q u raw
    cases raw with
    | valueLet val lhs bodyTyped =>
      exact (transferMode true body enums _ _ 0 rhs target live spliced).1
        (dropPolyForward enums ctx rhs) _ _ bodyTyped
    | monoLet lhs bodyTyped =>
      exact (transferMode true body enums _ _ 0 rhs target live spliced).1
        (dropMonoForward enums ctx rhs _ lhs) _ _ bodyTyped
    | other impossible _ => exact False.elim impossible
  · intro changed
    have before := (transferMode true body enums _ _ 0 rhs target live spliced).2
      (dropPolyBackward enums ctx rhs) _ _ changed
    obtain ⟨mode,u,read⟩ := reads_of_use before 0 (.poly rhs ctx) rfl used
    cases read with
    | poly liveRhs =>
      obtain ⟨_,lhs⟩ := value_has_producer liveRhs live value
      exact LocalTyping.letValue value lhs before

-- The unused branch deliberately retains the old liveness guard.
def atRootUsed (arity : Nat) (rhs body : Expr) : Expr :=
  if rhs.isValue && usesSlot 0 body then
    match spliceMode true arity 0 rhs body with
    | some substituted => substituted
    | none => atRoot arity rhs body
  else atRoot arity rhs body

theorem atRootUsed_iff (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    (rhs body : Expr) {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.letE rhs body) t ↔ LocalTyping enums ctx (atRootUsed ctx.length rhs body) t := by
  cases use : rhs.isValue && usesSlot 0 body with
  | false => simpa only [atRootUsed,use,Bool.false_eq_true,ite_false] using atRoot_iff enums ctx live rhs body t
  | true =>
    obtain ⟨value,used⟩ := Bool.and_eq_true_iff.mp use
    cases spliced : spliceMode true ctx.length 0 rhs body with
    | none =>
      simpa only [atRootUsed,use,ite_true,spliced] using atRoot_iff enums ctx live rhs body t
    | some target =>
      simpa only [atRootUsed,use,ite_true,spliced] using
        exact_drop_used_value enums ctx live rhs body target value used spliced t

end Yulang.Goal.InlineGuard
