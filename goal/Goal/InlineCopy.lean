import Goal.FloatComputedArgument

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineCopy

open AliasVariables TypingLayer AliasScope FloatComputedArgument

abbrev raise (arity : Nat) (replacement : Expr) : Option Expr :=
  erase (shiftPositions arity) replacement

def select (slot : Nat) (replacement : Expr) (index : Nat) : Expr :=
  if slot=index then replacement else .var index

/- Replace one lexical position, keeping a reserved dummy position. Only
copies of the RHS are shifted beneath subsequent binders. -/
mutual
  def splice (arity slot : Nat) (replacement : Expr) : Expr → Option Expr
    | .var i => some (select slot replacement i)
    | .lit v => some (.lit v)
    | .lam body => do
      let moved ← raise arity replacement
      let next ← splice (arity+1) (slot+1) moved body
      pure (.lam next)
    | .app f a => do
      let f' ← splice arity slot replacement f
      let a' ← splice arity slot replacement a
      pure (.app f' a')
    | .record rows => (spliceRows arity slot replacement rows).map Expr.record
    | .field source label => (splice arity slot replacement source).map (fun x => .field x label)
    | _ => none
  termination_by structural e => e

  def spliceRows (arity slot : Nat) (replacement : Expr) :
      List (Nat × Expr) → Option (List (Nat × Expr))
    | [] => some []
    | (label,e)::rest => do
      let head ← splice arity slot replacement e
      let tail ← spliceRows arity slot replacement rest
      pure ((label,head)::tail)
  termination_by structural rows => rows
end

def ReadsForward (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) : Prop :=
  ∀ i p (t : Ty Empty p), LocalTyping enums src (.var i) t →
    LocalTyping enums dst (select slot replacement i) t

def ReadsBackward (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) : Prop :=
  ∀ i p (t : Ty Empty p), LocalTyping enums dst (select slot replacement i) t →
    LocalTyping enums src (.var i) t

theorem sameHeadForward {enums : List EnumDecl} {src dst : List Binding} {slot : Nat}
    {replacement moved : Expr} (known : ReadsForward enums src dst slot replacement)
    (live : AllLive enums dst) (next : raise dst.length replacement = some moved) (b : Binding) :
    ReadsForward enums (b::src) (b::dst) (slot+1) moved := by
  intro i p t typed
  cases i with
  | zero => simpa [select] using (relocate (dst := b::dst) (j := 0) typed rfl)
  | succ i =>
    have earlier := known i p t (relocate (dst := src) (j := i) typed rfl)
    by_cases same : slot=i
    · rw [show slot+1=i+1 from congrArg Nat.succ same,select,ite_eq_left rfl]
      exact (weaken_iff enums dst b live replacement moved next t).mp (by simpa [select,same] using earlier)
    · have different : slot+1 ≠ i+1 := fun e => same (Nat.succ.inj e)
      rw [select,ite_eq_right different]
      exact relocate (show LocalTyping enums dst (.var i) t by simpa [select,same] using earlier) rfl

theorem sameHeadBackward {enums : List EnumDecl} {src dst : List Binding} {slot : Nat}
    {replacement moved : Expr} (known : ReadsBackward enums src dst slot replacement)
    (live : AllLive enums dst) (next : raise dst.length replacement = some moved) (b : Binding) :
    ReadsBackward enums (b::src) (b::dst) (slot+1) moved := by
  intro i p t typed
  cases i with
  | zero =>
    exact relocate (show LocalTyping enums (b::dst) (.var 0) t by simpa [select] using typed) rfl
  | succ i =>
    by_cases same : slot=i
    · have inner : LocalTyping enums (b::dst) moved t := by simpa [select,same] using typed
      have before := (weaken_iff enums dst b live replacement moved next t).mpr inner
      exact relocate (known i p t (by simpa [select,same] using before)) rfl
    · have different : slot+1 ≠ i+1 := fun e => same (Nat.succ.inj e)
      have atVar : LocalTyping enums (b::dst) (.var (i+1)) t := by
        simpa only [select,ite_eq_right different] using typed
      exact relocate (known i p t (by
        rw [select,ite_eq_right same]
        exact relocate atVar rfl)) rfl

private def Transfer (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement source target : Expr) : Prop :=
  (ReadsForward enums src dst slot replacement →
    ∀ p (t : Ty Empty p), LocalTyping enums src source t → LocalTyping enums dst target t) ∧
  (ReadsBackward enums src dst slot replacement →
    ∀ p (t : Ty Empty p), LocalTyping enums dst target t → LocalTyping enums src source t)

private def RowsTransfer (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) (source target : List (Nat × Expr)) : Prop :=
  (ReadsForward enums src dst slot replacement →
    ∀ r, FieldsTyping enums src source r → FieldsTyping enums dst target r) ∧
  (ReadsBackward enums src dst slot replacement →
    ∀ r, FieldsTyping enums dst target r → FieldsTyping enums src source r)

private def GoalAt (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement target : Expr),
    AllLive enums dst → splice dst.length slot replacement source = some target →
    Transfer enums src dst slot replacement source target

private def RowsAt (source : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement : Expr)
    (target : List (Nat × Expr)), AllLive enums dst →
    spliceRows dst.length slot replacement source = some target →
    RowsTransfer enums src dst slot replacement source target

/-- The substitutions are proven in both directions at every producer and
demand type. A caller may also use only the forward part for a monomorphic
binding knowing the producer judgment used when it was bound. -/
theorem transfer (source : Expr) : GoalAt source := by
  apply Expr.rec (motive_1 := GoalAt) (motive_2 := RowsAt)
    (motive_3 := fun _ => True) (motive_4 := fun p => GoalAt p.2)
    (motive_5 := fun _ => True) (t := source)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i enums src dst slot replacement target live compiled
    simp only [splice,Option.some.injEq] at compiled
    subst target
    exact ⟨fun f p t => f i p t, fun f p t => f i p t⟩
  case lit =>
    intro v enums src dst slot replacement target live compiled
    simp only [splice,Option.some.injEq] at compiled
    subst target
    constructor <;> intro moved p t old
    · apply TypingLayer.map old dst _
      intro q u raw
      cases raw with
      | literal v => exact LiteralLet.literalTyped enums dst v
      | other impossible _ => exact False.elim impossible
    · apply TypingLayer.map old src _
      intro q u raw
      cases raw with
      | literal v => exact LiteralLet.literalTyped enums src v
      | other impossible _ => exact False.elim impossible
  case lam =>
    intro body ih enums src dst slot replacement target live compiled
    cases raised : raise dst.length replacement with
    | none => simp [splice,raised] at compiled
    | some moved =>
      cases inner : splice (dst.length+1) (slot+1) moved body with
      | none => simp [splice,raised,inner] at compiled
      | some next =>
        simp [splice,raised,inner] at compiled
        subst target
        constructor <;> intro movedRead p t old
        · apply TypingLayer.map old dst _
          intro q u raw
          cases raw with
          | lambda original =>
            apply LocalTyping.lam
            exact (ih enums _ _ _ moved _ (liveCons live (parameterLives enums _)) inner).1
              (sameHeadForward movedRead live raised _) _ _ original
          | other impossible _ => exact False.elim impossible
        · apply TypingLayer.map old src _
          intro q u raw
          cases raw with
          | lambda original =>
            apply LocalTyping.lam
            exact (ih enums _ _ _ moved _ (liveCons live (parameterLives enums _)) inner).2
              (sameHeadBackward movedRead live raised _) _ _ original
          | other impossible _ => exact False.elim impossible
  case app =>
    intro f a fIH aIH enums src dst slot replacement target live compiled
    cases rf : splice dst.length slot replacement f <;>
      cases ra : splice dst.length slot replacement a <;> simp [splice,rf,ra] at compiled
    subst target
    have fn := fIH enums src dst slot replacement _ live rf
    have arg := aIH enums src dst slot replacement _ live ra
    constructor <;> intro moved p t old
    · apply TypingLayer.map old dst _
      intro q u raw
      cases raw with
      | applyE hf ha => exact LocalTyping.app (fn.1 moved _ _ hf) (arg.1 moved _ _ ha)
      | other impossible _ => exact False.elim impossible
    · apply TypingLayer.map old src _
      intro q u raw
      cases raw with
      | applyE hf ha => exact LocalTyping.app (fn.2 moved _ _ hf) (arg.2 moved _ _ ha)
      | other impossible _ => exact False.elim impossible
  case letE => intro _ _ _ _ _ _ _ _ _ _ _ finished; simp [splice] at finished
  case record =>
    intro fields ih enums src dst slot replacement target live compiled
    cases rr : spliceRows dst.length slot replacement fields <;> simp [splice,rr] at compiled
    subst target
    have rows := ih enums src dst slot replacement _ live rr
    constructor <;> intro moved p t old
    · apply TypingLayer.map old dst _
      intro q u raw
      cases raw with
      | recordE r => exact LocalTyping.record (rows.1 moved _ r)
      | other impossible _ => exact False.elim impossible
    · apply TypingLayer.map old src _
      intro q u raw
      cases raw with
      | recordE r => exact LocalTyping.record (rows.2 moved _ r)
      | other impossible _ => exact False.elim impossible
  case field =>
    intro s label ih enums src dst slot replacement target live compiled
    cases rs : splice dst.length slot replacement s <;> simp [splice,rs] at compiled
    subst target
    have inner := ih enums src dst slot replacement _ live rs
    constructor <;> intro moved p t old
    · apply TypingLayer.map old dst _
      intro q u raw
      cases raw with
      | fieldE r => exact LocalTyping.field (inner.1 moved _ _ r)
      | other impossible _ => exact False.elim impossible
    · apply TypingLayer.map old src _
      intro q u raw
      cases raw with
      | fieldE r => exact LocalTyping.field (inner.2 moved _ _ r)
      | other impossible _ => exact False.elim impossible
  case ctor => intro _ _ _ _ _ _ _ _ _ finished; simp [splice] at finished
  case caseE => intro _ _ _ _ _ _ _ _ _ _ _ finished; simp [splice] at finished
  case nil =>
    intro enums src dst slot replacement target live compiled
    simp [spliceRows] at compiled
    subst target
    exact ⟨fun _ _ typed => by cases typed; exact .nil,
      fun _ _ typed => by cases typed; exact .nil⟩
  case cons =>
    intro head tail ihHead ihTail enums src dst slot replacement target live compiled
    rcases head with ⟨label,e⟩
    cases rh : splice dst.length slot replacement e <;>
      cases rt : spliceRows dst.length slot replacement tail <;> simp [spliceRows,rh,rt] at compiled
    subst target
    have first := ihHead enums src dst slot replacement _ live rh
    have rest := ihTail enums src dst slot replacement _ live rt
    exact ⟨fun moved _ typed => by
      cases typed with | cons h t => exact .cons (first.1 moved _ _ h) (rest.1 moved _ t),
      fun moved _ typed => by
      cases typed with | cons h t => exact .cons (first.2 moved _ _ h) (rest.2 moved _ t)⟩
  case mk => intro _ _ ih; exact ih

end Yulang.Goal.InlineCopy
