import Goal.FloatComputedArgument

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineCopy

open AliasVariables TypingLayer AliasScope FloatComputedArgument

abbrev raise (arity : Nat) (replacement : Expr) : Option Expr :=
  erase (shiftPositions arity) replacement

def raiseMany (arity : Nat) : Nat → Expr → Option Expr
  | 0, replacement => some replacement
  | count+1, replacement =>
    (raiseMany arity count replacement).bind (raise (arity+count))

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
    | .letE rhs body => do
      let r ← splice arity slot replacement rhs
      let moved ← raise arity replacement
      let b ← splice (arity+1) (slot+1) moved body
      if rhs.isValue = r.isValue then some (.letE r b) else none
    | .record rows => (spliceRows arity slot replacement rows).map Expr.record
    | .field source label => (splice arity slot replacement source).map (fun x => .field x label)
    | .ctor family tag => some (.ctor family tag)
    | .caseE source arms => do
      let src ← splice arity slot replacement source
      let each ← spliceArms arity slot replacement arms
      some (.caseE src each)
  termination_by structural e => e

  def spliceRows (arity slot : Nat) (replacement : Expr) :
      List (Nat × Expr) → Option (List (Nat × Expr))
    | [] => some []
    | (label,e)::rest => do
      let head ← splice arity slot replacement e
      let tail ← spliceRows arity slot replacement rest
      pure ((label,head)::tail)
  termination_by structural rows => rows
  def spliceArms (arity slot : Nat) (replacement : Expr) :
      List (Pattern × Expr) → Option (List (Pattern × Expr))
    | [] => some []
    | (pat,e)::rest => do
      let k := binderCount pat
      let moved ← raiseMany arity k replacement
      let head ← splice (arity+k) (slot+k) moved e
      let tail ← spliceArms arity slot replacement rest
      pure ((pat,head)::tail)
  termination_by structural arms => arms

end

def ReadsForward (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) : Prop :=
  ∀ i p (t : Ty Empty p), LocalTyping enums src (.var i) t →
    LocalTyping enums dst (select slot replacement i) t

def ReadsBackward (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) : Prop :=
  ∀ i p (t : Ty Empty p), LocalTyping enums dst (select slot replacement i) t →
    LocalTyping enums src (.var i) t

theorem withHeadForward {enums : List EnumDecl} {src dst : List Binding} {slot : Nat}
    {replacement moved : Expr} (known : ReadsForward enums src dst slot replacement)
    (live : AllLive enums dst) (next : raise dst.length replacement = some moved) (l r : Binding)
    (binding : ∀ {p : Polarity} {t : Ty Empty p}, BindingTyping enums l t → BindingTyping enums r t) :
    ReadsForward enums (l::src) (r::dst) (slot+1) moved := by
  intro i p t typed
  cases i with
  | zero =>
    simp only [select,Nat.succ_ne_zero,ite_false]
    apply AliasVariables.transport typed (r::dst) 0
    intro seen p val atHead member
    simp at atHead
    subst seen
    exact LocalTyping.var rfl (binding member)
  | succ i =>
    have earlier := known i p t (relocate (dst := src) (j := i) typed rfl)
    by_cases same : slot=i
    · rw [show slot+1=i+1 from congrArg Nat.succ same,select,ite_eq_left rfl]
      exact (weaken_iff enums dst r live replacement moved next t).mp (by simpa [select,same] using earlier)
    · have different : slot+1 ≠ i+1 := fun e => same (Nat.succ.inj e)
      rw [select,ite_eq_right different]
      exact relocate (show LocalTyping enums dst (.var i) t by simpa [select,same] using earlier) rfl

theorem withHeadBackward {enums : List EnumDecl} {src dst : List Binding} {slot : Nat}
    {replacement moved : Expr} (known : ReadsBackward enums src dst slot replacement)
    (live : AllLive enums dst) (next : raise dst.length replacement = some moved) (l r : Binding)
    (binding : ∀ {p : Polarity} {t : Ty Empty p}, BindingTyping enums r t → BindingTyping enums l t) :
    ReadsBackward enums (l::src) (r::dst) (slot+1) moved := by
  intro i p t typed
  cases i with
  | zero =>
    have variableAt : LocalTyping enums (r::dst) (.var 0) t := by simpa [select] using typed
    apply AliasVariables.transport variableAt (l::src) 0
    intro seen p val atHead member
    simp at atHead
    subst seen
    exact LocalTyping.var rfl (binding member)
  | succ i =>
    by_cases same : slot=i
    · have inner : LocalTyping enums (r::dst) moved t := by simpa [select,same] using typed
      have before := (weaken_iff enums dst r live replacement moved next t).mpr inner
      exact relocate (known i p t (by simpa [select,same] using before)) rfl
    · have different : slot+1 ≠ i+1 := fun e => same (Nat.succ.inj e)
      have atVar : LocalTyping enums (r::dst) (.var (i+1)) t := by
        simpa only [select,ite_eq_right different] using typed
      exact relocate (known i p t (by
        rw [select,ite_eq_right same]
        exact relocate atVar rfl)) rfl

theorem withManyForward {enums : List EnumDecl} {src dst : List Binding}
    {slot : Nat} {replacement moved : Expr} (known : ReadsForward enums src dst slot replacement)
    (live : AllLive enums dst) (vals : List MonoTy)
    (next : raiseMany dst.length vals.length replacement = some moved) :
    ReadsForward enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
      (slot+vals.length) moved := by
  induction vals generalizing moved with
  | nil =>
    simp [raiseMany] at next
    subst moved
    exact known
  | cons b tail ih =>
    cases partly : raiseMany dst.length tail.length replacement with
    | none => simp [raiseMany,partly] at next
    | some old =>
      have lifted : raise (tail.map Binding.mono++dst).length old = some moved := by
        change (raiseMany dst.length tail.length replacement).bind
          (raise (dst.length+tail.length)) = some moved at next
        rw [partly] at next
        simpa only [Option.bind,List.length_append,List.length_map,Nat.add_comm] using next
      simpa [List.length_cons,Nat.add_assoc] using
        withHeadForward (ih partly) (prefixLive enums dst tail live) lifted (.mono b) (.mono b) id

theorem withManyBackward {enums : List EnumDecl} {src dst : List Binding}
    {slot : Nat} {replacement moved : Expr} (known : ReadsBackward enums src dst slot replacement)
    (live : AllLive enums dst) (vals : List MonoTy)
    (next : raiseMany dst.length vals.length replacement = some moved) :
    ReadsBackward enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
      (slot+vals.length) moved := by
  induction vals generalizing moved with
  | nil =>
    simp [raiseMany] at next
    subst moved
    exact known
  | cons b tail ih =>
    cases partly : raiseMany dst.length tail.length replacement with
    | none => simp [raiseMany,partly] at next
    | some old =>
      have lifted : raise (tail.map Binding.mono++dst).length old = some moved := by
        change (raiseMany dst.length tail.length replacement).bind
          (raise (dst.length+tail.length)) = some moved at next
        rw [partly] at next
        simpa only [Option.bind,List.length_append,List.length_map,Nat.add_comm] using next
      simpa [List.length_cons,Nat.add_assoc] using
        withHeadBackward (ih partly) (prefixLive enums dst tail live) lifted (.mono b) (.mono b) id

theorem same_arm_patterns (arity slot : Nat) (replacement : Expr) (source target : List (Pattern × Expr))
    (done : spliceArms arity slot replacement source = some target) :
    target.map Prod.fst = source.map Prod.fst := by
  induction source generalizing target with
  | nil => simp [spliceArms] at done; subst target; rfl
  | cons head tail ih =>
    rcases head with ⟨pat,e⟩
    cases r : raiseMany arity (binderCount pat) replacement with
    | none => simp [spliceArms,r] at done
    | some lifted =>
      cases h : splice (arity+binderCount pat) (slot+binderCount pat) lifted e <;>
        cases t : spliceArms arity slot replacement tail <;> simp [spliceArms,r,h,t] at done
      subst target
      simp only [List.map_cons,ih _ t]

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

private def ArmsTransfer (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) (source target : List (Pattern × Expr)) : Prop :=
  (ReadsForward enums src dst slot replacement →
    ∀ input out, ArmsTyping enums src input source out → ArmsTyping enums dst input target out) ∧
  (ReadsBackward enums src dst slot replacement →
    ∀ input out, ArmsTyping enums dst input target out → ArmsTyping enums src input source out)

private def GoalAt (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement target : Expr),
    AllLive enums dst → splice dst.length slot replacement source = some target →
    Transfer enums src dst slot replacement source target

private def RowsAt (source : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement : Expr)
    (target : List (Nat × Expr)), AllLive enums dst →
    spliceRows dst.length slot replacement source = some target →
    RowsTransfer enums src dst slot replacement source target

private def ArmsAt (source : List (Pattern × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement : Expr)
    (target : List (Pattern × Expr)), AllLive enums dst →
    spliceArms dst.length slot replacement source = some target →
    ArmsTransfer enums src dst slot replacement source target

/-- The substitutions are proven in both directions at every producer and
demand type. A caller may also use only the forward part for a monomorphic
binding knowing the producer judgment used when it was bound. -/
theorem transfer (source : Expr) : GoalAt source := by
  apply Expr.rec (motive_1 := GoalAt) (motive_2 := RowsAt)
    (motive_3 := ArmsAt) (motive_4 := fun p => GoalAt p.2)
    (motive_5 := fun p => GoalAt p.2) (t := source)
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
              (withHeadForward movedRead live raised _ _ id) _ _ original
          | other impossible _ => exact False.elim impossible
        · apply TypingLayer.map old src _
          intro q u raw
          cases raw with
          | lambda original =>
            apply LocalTyping.lam
            exact (ih enums _ _ _ moved _ (liveCons live (parameterLives enums _)) inner).2
              (withHeadBackward movedRead live raised _ _ id) _ _ original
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
  case letE =>
    intro rhs body rhsIH bodyIH enums src dst slot replacement target live compiled
    cases moved : raise dst.length replacement <;>
      cases r : splice dst.length slot replacement rhs <;> simp [splice,moved,r] at compiled
    rename_i next rhs'
    cases b : splice (dst.length+1) (slot+1) next body with
    | none => simp [b] at compiled
    | some body' =>
      by_cases restriction : rhs.isValue = rhs'.isValue
      · simp [b,restriction] at compiled
        subst target
        have goRhs := rhsIH enums src dst slot replacement rhs' live r
        constructor <;> intro mapped p t typed
        · apply TypingLayer.map typed dst _
          intro q u raw
          cases raw with
          | valueLet val rTyped bTyped =>
            have good := goRhs.1 mapped _ _ rTyped
            refine LocalTyping.letValue (restriction.symm.trans val) good ?_
            refine (bodyIH enums _ _ _ next body' (liveCons live ⟨_,BindingTyping.poly good⟩) b).1
              (withHeadForward mapped live moved _ _ ?_) _ _ bTyped
            intro mode ty old
            cases old with
            | poly prior => exact BindingTyping.poly (goRhs.1 mapped _ _ prior)
          | monoLet rTyped bTyped =>
            have good := goRhs.1 mapped _ _ rTyped
            exact LocalTyping.letMono good
              ((bodyIH enums _ _ _ next body' (liveCons live ⟨_,BindingTyping.mono⟩) b).1
                (withHeadForward mapped live moved _ _ id) _ _ bTyped)
          | other impossible _ => exact False.elim impossible
        · apply TypingLayer.map typed src _
          intro q u raw
          cases raw with
          | valueLet val rTyped bTyped =>
            have good := goRhs.2 mapped _ _ rTyped
            refine LocalTyping.letValue (restriction.trans val) good ?_
            refine (bodyIH enums _ _ _ next body' (liveCons live ⟨_,BindingTyping.poly rTyped⟩) b).2
              (withHeadBackward mapped live moved _ _ ?_) _ _ bTyped
            intro mode ty old
            cases old with
            | poly prior => exact BindingTyping.poly (goRhs.2 mapped _ _ prior)
          | monoLet rTyped bTyped =>
            have good := goRhs.2 mapped _ _ rTyped
            exact LocalTyping.letMono good
              ((bodyIH enums _ _ _ next body' (liveCons live ⟨_,BindingTyping.mono⟩) b).2
                (withHeadBackward mapped live moved _ _ id) _ _ bTyped)
          | other impossible _ => exact False.elim impossible
      · simp [b,restriction] at compiled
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
  case ctor =>
    intro family tag enums src dst slot replacement target live done
    simp [splice] at done
    subst target
    exact ⟨fun _ _ _ typed => TypingLayer.ctor_context typed dst,
      fun _ _ _ typed => TypingLayer.ctor_context typed src⟩
  case caseE =>
    intro e arms eIH aIH enums src dst slot replacement target live done
    cases root : splice dst.length slot replacement e <;>
      cases each : spliceArms dst.length slot replacement arms <;> simp [splice,root,each] at done
    subst target
    have matchers := same_arm_patterns dst.length slot replacement arms _ each
    have send := eIH enums src dst slot replacement _ live root
    have branch := aIH enums src dst slot replacement _ live each
    constructor <;> intro mapped p t typed
    · apply TypingLayer.map typed dst _
      intro q u raw
      cases raw with
      | caseDirect before nonempty cover messages =>
        exact ClosedCase.localTypingWithCover ⟨[],enums⟩ dst _ _ _ _
          (same_patterns_nonempty matchers nonempty) (ClosedCase.covered_relabel_bodies matchers cover)
          (send.1 mapped _ _ before) (branch.1 mapped _ _ messages)
      | other impossible _ => exact False.elim impossible
    · apply TypingLayer.map typed src _
      intro q u raw
      cases raw with
      | caseDirect before nonempty cover messages =>
        exact ClosedCase.localTypingWithCover ⟨[],enums⟩ src _ _ _ _
          (same_patterns_nonempty matchers.symm nonempty) (ClosedCase.covered_relabel_bodies matchers.symm cover)
          (send.2 mapped _ _ before) (branch.2 mapped _ _ messages)
      | other impossible _ => exact False.elim impossible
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
  case nil =>
    intro enums src dst slot replacement target live done
    simp [spliceArms] at done
    subst target
    exact ⟨fun _ _ _ _ => .nil,fun _ _ _ _ => .nil⟩
  case cons =>
    intro head tail headIH tailIH enums src dst slot replacement target live done
    rcases head with ⟨pat,body⟩
    cases elevated : raiseMany dst.length (binderCount pat) replacement with
    | none => simp [spliceArms,elevated] at done
    | some raised =>
      cases h : splice (dst.length+binderCount pat) (slot+binderCount pat) raised body <;>
        cases t : spliceArms dst.length slot replacement tail <;> simp [spliceArms,elevated,h,t] at done
      subst target
      have later := tailIH enums src dst slot replacement _ live t
      constructor <;> intro mapped input out typed
      · cases typed with
        | cons chosen here tail =>
          rename_i vals
          have count := matches_length chosen
          have padded := withManyForward mapped live vals (by simpa only [count] using elevated)
          have comp := headIH enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
            (slot+binderCount pat) raised _ (prefixLive enums dst vals live)
            (by simpa [count,Nat.add_comm] using h)
          exact ArmsTyping.cons chosen (comp.1 (by simpa only [count] using padded) _ _ here)
            (later.1 mapped _ _ tail)
      · cases typed with
        | cons chosen here tail =>
          rename_i vals
          have count := matches_length chosen
          have padded := withManyBackward mapped live vals (by simpa only [count] using elevated)
          have comp := headIH enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
            (slot+binderCount pat) raised _ (prefixLive enums dst vals live)
            (by simpa [count,Nat.add_comm] using h)
          exact ArmsTyping.cons chosen (comp.2 (by simpa only [count] using padded) _ _ here)
            (later.2 mapped _ _ tail)
  case mk => intro _ _ ih; exact ih
  case mk => intro _ _ ih; exact ih

end Yulang.Goal.InlineCopy
