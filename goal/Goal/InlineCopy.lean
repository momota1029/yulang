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

/-- Surviving references shift by one only when the substituted binder is
removed. Keeping it is still useful for lowering a value let to a checked
monomorphic guard. -/
def remainingIndex (drop : Bool) (slot index : Nat) : Nat :=
  if drop && decide (slot < index) then index - 1 else index

def selectMode (drop : Bool) (slot : Nat) (replacement : Expr) (index : Nat) : Expr :=
  if slot = index then replacement else .var (remainingIndex drop slot index)

theorem remaining_succ (drop : Bool) (slot i : Nat) :
    remainingIndex drop (slot+1) (i+1) = remainingIndex drop slot i + 1 := by
  cases drop
  · simp [remainingIndex]
  · by_cases h : slot < i
    · have ht : slot+1 < i+1 := by omega
      simp [remainingIndex,h,ht]
      omega
    · have ht : ¬ (slot+1 < i+1) := by omega
      simp [remainingIndex,h,ht]

abbrev select := selectMode false

mutual
  def spliceMode (drop : Bool) (arity slot : Nat) (replacement : Expr) : Expr → Option Expr
    | .var i => some (selectMode drop slot replacement i)
    | .lit v => some (.lit v)
    | .lam body => do
      let moved ← raise arity replacement
      let next ← spliceMode drop (arity+1) (slot+1) moved body
      pure (.lam next)
    | .app f a => do
      let f' ← spliceMode drop arity slot replacement f
      let a' ← spliceMode drop arity slot replacement a
      pure (.app f' a')
    | .letE rhs body => do
      let r ← spliceMode drop arity slot replacement rhs
      let moved ← raise arity replacement
      let b ← spliceMode drop (arity+1) (slot+1) moved body
      if rhs.isValue = r.isValue then some (.letE r b) else none
    | .record rows => (spliceRowsMode drop arity slot replacement rows).map Expr.record
    | .field source label => (spliceMode drop arity slot replacement source).map (fun x => .field x label)
    | .ctor family tag => some (.ctor family tag)
    | .caseE source arms => do
      let src ← spliceMode drop arity slot replacement source
      let each ← spliceArmsMode drop arity slot replacement arms
      some (.caseE src each)
  termination_by structural e => e

  def spliceRowsMode (drop : Bool) (arity slot : Nat) (replacement : Expr) :
      List (Nat × Expr) → Option (List (Nat × Expr))
    | [] => some []
    | (label,e)::rest => do
      let head ← spliceMode drop arity slot replacement e
      let tail ← spliceRowsMode drop arity slot replacement rest
      pure ((label,head)::tail)
  termination_by structural rows => rows
  def spliceArmsMode (drop : Bool) (arity slot : Nat) (replacement : Expr) :
      List (Pattern × Expr) → Option (List (Pattern × Expr))
    | [] => some []
    | (pat,e)::rest => do
      let k := binderCount pat
      let moved ← raiseMany arity k replacement
      let head ← spliceMode drop (arity+k) (slot+k) moved e
      let tail ← spliceArmsMode drop arity slot replacement rest
      pure ((pat,head)::tail)
  termination_by structural arms => arms

end

def ModeForward (drop : Bool) (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) : Prop :=
  ∀ i p (t : Ty Empty p), LocalTyping enums src (.var i) t →
    LocalTyping enums dst (selectMode drop slot replacement i) t

def ModeBackward (drop : Bool) (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) : Prop :=
  ∀ i p (t : Ty Empty p), LocalTyping enums dst (selectMode drop slot replacement i) t →
    LocalTyping enums src (.var i) t

theorem headForward {drop : Bool} {enums : List EnumDecl} {src dst : List Binding} {slot : Nat}
    {replacement moved : Expr} (known : ModeForward drop enums src dst slot replacement)
    (live : AllLive enums dst) (next : raise dst.length replacement = some moved) (l r : Binding)
    (binding : ∀ {p : Polarity} {t : Ty Empty p}, BindingTyping enums l t → BindingTyping enums r t) :
    ModeForward drop enums (l::src) (r::dst) (slot+1) moved := by
  intro i p t typed
  cases i with
  | zero =>
    simp only [selectMode,Nat.succ_ne_zero,ite_false]
    have zero : remainingIndex drop (slot+1) 0 = 0 := by simp [remainingIndex]
    rw [zero]
    apply AliasVariables.transport typed (r::dst) 0
    intro seen p val atHead member
    simp at atHead
    subst seen
    exact LocalTyping.var rfl (binding member)
  | succ i =>
    have earlier := known i p t (relocate (dst := src) (j := i) typed rfl)
    by_cases same : slot=i
    · rw [show slot+1=i+1 from congrArg Nat.succ same,selectMode,ite_eq_left rfl]
      exact (weaken_iff enums dst r live replacement moved next t).mp (by simpa [selectMode,same] using earlier)
    · have different : slot+1 ≠ i+1 := fun e => same (Nat.succ.inj e)
      rw [selectMode,ite_eq_right different,remaining_succ]
      exact relocate (show LocalTyping enums dst (.var (remainingIndex drop slot i)) t by
        simpa [selectMode,same] using earlier) rfl

theorem headBackward {drop : Bool} {enums : List EnumDecl} {src dst : List Binding}
    {slot : Nat} {replacement moved : Expr} (known : ModeBackward drop enums src dst slot replacement)
    (live : AllLive enums dst) (next : raise dst.length replacement = some moved) (l r : Binding)
    (binding : ∀ {p : Polarity} {t : Ty Empty p}, BindingTyping enums r t → BindingTyping enums l t) :
    ModeBackward drop enums (l::src) (r::dst) (slot+1) moved := by
  intro i p t typed
  cases i with
  | zero =>
    have variableAt : LocalTyping enums (r::dst) (.var 0) t := by simpa [selectMode,remainingIndex] using typed
    apply AliasVariables.transport variableAt (l::src) 0
    intro seen p val atHead member
    simp at atHead
    subst seen
    exact LocalTyping.var rfl (binding member)
  | succ i =>
    by_cases same : slot=i
    · have inner : LocalTyping enums (r::dst) moved t := by simpa [selectMode,same] using typed
      have before := (weaken_iff enums dst r live replacement moved next t).mpr inner
      exact relocate (known i p t (by simpa [selectMode,same] using before)) rfl
    · have different : slot+1 ≠ i+1 := fun e => same (Nat.succ.inj e)
      have atVar : LocalTyping enums (r::dst) (.var (remainingIndex drop slot i + 1)) t := by
        simpa only [selectMode,ite_eq_right different,remaining_succ] using typed
      exact relocate (known i p t (by
        rw [selectMode,ite_eq_right same]
        exact relocate atVar rfl)) rfl

theorem manyForward {drop : Bool} {enums : List EnumDecl} {src dst : List Binding}
    {slot : Nat} {replacement moved : Expr} (known : ModeForward drop enums src dst slot replacement)
    (live : AllLive enums dst) (vals : List MonoTy)
    (next : raiseMany dst.length vals.length replacement = some moved) :
    ModeForward drop enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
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
        headForward (ih partly) (prefixLive enums dst tail live) lifted (.mono b) (.mono b) id

theorem manyBackward {drop : Bool} {enums : List EnumDecl} {src dst : List Binding}
    {slot : Nat} {replacement moved : Expr} (known : ModeBackward drop enums src dst slot replacement)
    (live : AllLive enums dst) (vals : List MonoTy)
    (next : raiseMany dst.length vals.length replacement = some moved) :
    ModeBackward drop enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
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
        headBackward (ih partly) (prefixLive enums dst tail live) lifted (.mono b) (.mono b) id

theorem mode_arm_patterns (drop : Bool) (arity slot : Nat) (replacement : Expr) (source target : List (Pattern × Expr))
    (done : spliceArmsMode drop arity slot replacement source = some target) :
    target.map Prod.fst = source.map Prod.fst := by
  induction source generalizing target with
  | nil => simp [spliceArmsMode] at done; subst target; rfl
  | cons head tail ih =>
    rcases head with ⟨pat,e⟩
    cases r : raiseMany arity (binderCount pat) replacement with
    | none => simp [spliceArmsMode,r] at done
    | some lifted =>
      cases h : spliceMode drop (arity+binderCount pat) (slot+binderCount pat) lifted e <;>
        cases t : spliceArmsMode drop arity slot replacement tail <;> simp [spliceArmsMode,r,h,t] at done
      subst target
      simp only [List.map_cons,ih _ t]

private def Transfer (drop : Bool) (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement source target : Expr) : Prop :=
  (ModeForward drop enums src dst slot replacement →
    ∀ p (t : Ty Empty p), LocalTyping enums src source t → LocalTyping enums dst target t) ∧
  (ModeBackward drop enums src dst slot replacement →
    ∀ p (t : Ty Empty p), LocalTyping enums dst target t → LocalTyping enums src source t)

private def RowsTransfer (drop : Bool) (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) (source target : List (Nat × Expr)) : Prop :=
  (ModeForward drop enums src dst slot replacement →
    ∀ r, FieldsTyping enums src source r → FieldsTyping enums dst target r) ∧
  (ModeBackward drop enums src dst slot replacement →
    ∀ r, FieldsTyping enums dst target r → FieldsTyping enums src source r)

private def ArmsTransfer (drop : Bool) (enums : List EnumDecl) (src dst : List Binding) (slot : Nat)
    (replacement : Expr) (source target : List (Pattern × Expr)) : Prop :=
  (ModeForward drop enums src dst slot replacement →
    ∀ input out, ArmsTyping enums src input source out → ArmsTyping enums dst input target out) ∧
  (ModeBackward drop enums src dst slot replacement →
    ∀ input out, ArmsTyping enums dst input target out → ArmsTyping enums src input source out)

private def GoalAt (drop : Bool) (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement target : Expr),
    AllLive enums dst → spliceMode drop dst.length slot replacement source = some target →
    Transfer drop enums src dst slot replacement source target

private def RowsAt (drop : Bool) (source : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement : Expr)
    (target : List (Nat × Expr)), AllLive enums dst →
    spliceRowsMode drop dst.length slot replacement source = some target →
    RowsTransfer drop enums src dst slot replacement source target

private def ArmsAt (drop : Bool) (source : List (Pattern × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (slot : Nat) (replacement : Expr)
    (target : List (Pattern × Expr)), AllLive enums dst →
    spliceArmsMode drop dst.length slot replacement source = some target →
    ArmsTransfer drop enums src dst slot replacement source target

/-- The substitutions are proven in both directions at every producer and
demand type. A caller may also use only the forward part for a monomorphic
binding knowing the producer judgment used when it was bound. -/
theorem transferMode (drop : Bool) (source : Expr) : GoalAt drop source := by
  apply Expr.rec (motive_1 := GoalAt drop) (motive_2 := RowsAt drop)
    (motive_3 := ArmsAt drop) (motive_4 := fun p => GoalAt drop p.2)
    (motive_5 := fun p => GoalAt drop p.2) (t := source)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i enums src dst slot replacement target live compiled
    simp only [spliceMode,Option.some.injEq] at compiled
    subst target
    exact ⟨fun f p t => f i p t, fun f p t => f i p t⟩
  case lit =>
    intro v enums src dst slot replacement target live compiled
    simp only [spliceMode,Option.some.injEq] at compiled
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
    | none => simp [spliceMode,raised] at compiled
    | some moved =>
      cases inner : spliceMode drop (dst.length+1) (slot+1) moved body with
      | none => simp [spliceMode,raised,inner] at compiled
      | some next =>
        simp [spliceMode,raised,inner] at compiled
        subst target
        constructor <;> intro movedRead p t old
        · apply TypingLayer.map old dst _
          intro q u raw
          cases raw with
          | lambda original =>
            apply LocalTyping.lam
            exact (ih enums _ _ _ moved _ (liveCons live (parameterLives enums _)) inner).1
              (headForward movedRead live raised _ _ id) _ _ original
          | other impossible _ => exact False.elim impossible
        · apply TypingLayer.map old src _
          intro q u raw
          cases raw with
          | lambda original =>
            apply LocalTyping.lam
            exact (ih enums _ _ _ moved _ (liveCons live (parameterLives enums _)) inner).2
              (headBackward movedRead live raised _ _ id) _ _ original
          | other impossible _ => exact False.elim impossible
  case app =>
    intro f a fIH aIH enums src dst slot replacement target live compiled
    cases rf : spliceMode drop dst.length slot replacement f <;>
      cases ra : spliceMode drop dst.length slot replacement a <;> simp [spliceMode,rf,ra] at compiled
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
      cases r : spliceMode drop dst.length slot replacement rhs <;> simp [spliceMode,moved,r] at compiled
    rename_i next rhs'
    cases b : spliceMode drop (dst.length+1) (slot+1) next body with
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
              (headForward mapped live moved _ _ ?_) _ _ bTyped
            intro mode ty old
            cases old with
            | poly prior => exact BindingTyping.poly (goRhs.1 mapped _ _ prior)
          | monoLet rTyped bTyped =>
            have good := goRhs.1 mapped _ _ rTyped
            exact LocalTyping.letMono good
              ((bodyIH enums _ _ _ next body' (liveCons live ⟨_,BindingTyping.mono⟩) b).1
                (headForward mapped live moved _ _ id) _ _ bTyped)
          | other impossible _ => exact False.elim impossible
        · apply TypingLayer.map typed src _
          intro q u raw
          cases raw with
          | valueLet val rTyped bTyped =>
            have good := goRhs.2 mapped _ _ rTyped
            refine LocalTyping.letValue (restriction.trans val) good ?_
            refine (bodyIH enums _ _ _ next body' (liveCons live ⟨_,BindingTyping.poly rTyped⟩) b).2
              (headBackward mapped live moved _ _ ?_) _ _ bTyped
            intro mode ty old
            cases old with
            | poly prior => exact BindingTyping.poly (goRhs.2 mapped _ _ prior)
          | monoLet rTyped bTyped =>
            have good := goRhs.2 mapped _ _ rTyped
            exact LocalTyping.letMono good
              ((bodyIH enums _ _ _ next body' (liveCons live ⟨_,BindingTyping.mono⟩) b).2
                (headBackward mapped live moved _ _ id) _ _ bTyped)
          | other impossible _ => exact False.elim impossible
      · simp [b,restriction] at compiled
  case record =>
    intro fields ih enums src dst slot replacement target live compiled
    cases rr : spliceRowsMode drop dst.length slot replacement fields <;> simp [spliceMode,rr] at compiled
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
    cases rs : spliceMode drop dst.length slot replacement s <;> simp [spliceMode,rs] at compiled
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
    simp [spliceMode] at done
    subst target
    exact ⟨fun _ _ _ typed => TypingLayer.ctor_context typed dst,
      fun _ _ _ typed => TypingLayer.ctor_context typed src⟩
  case caseE =>
    intro e arms eIH aIH enums src dst slot replacement target live done
    cases root : spliceMode drop dst.length slot replacement e <;>
      cases each : spliceArmsMode drop dst.length slot replacement arms <;> simp [spliceMode,root,each] at done
    subst target
    have matchers := mode_arm_patterns drop dst.length slot replacement arms _ each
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
    simp [spliceRowsMode] at compiled
    subst target
    exact ⟨fun _ _ typed => by cases typed; exact .nil,
      fun _ _ typed => by cases typed; exact .nil⟩
  case cons =>
    intro head tail ihHead ihTail enums src dst slot replacement target live compiled
    rcases head with ⟨label,e⟩
    cases rh : spliceMode drop dst.length slot replacement e <;>
      cases rt : spliceRowsMode drop dst.length slot replacement tail <;> simp [spliceRowsMode,rh,rt] at compiled
    subst target
    have first := ihHead enums src dst slot replacement _ live rh
    have rest := ihTail enums src dst slot replacement _ live rt
    exact ⟨fun moved _ typed => by
      cases typed with | cons h t => exact .cons (first.1 moved _ _ h) (rest.1 moved _ t),
      fun moved _ typed => by
      cases typed with | cons h t => exact .cons (first.2 moved _ _ h) (rest.2 moved _ t)⟩
  case nil =>
    intro enums src dst slot replacement target live done
    simp [spliceArmsMode] at done
    subst target
    exact ⟨fun _ _ _ _ => .nil,fun _ _ _ _ => .nil⟩
  case cons =>
    intro head tail headIH tailIH enums src dst slot replacement target live done
    rcases head with ⟨pat,body⟩
    cases elevated : raiseMany dst.length (binderCount pat) replacement with
    | none => simp [spliceArmsMode,elevated] at done
    | some raised =>
      cases h : spliceMode drop (dst.length+binderCount pat) (slot+binderCount pat) raised body <;>
        cases t : spliceArmsMode drop dst.length slot replacement tail <;> simp [spliceArmsMode,elevated,h,t] at done
      subst target
      have later := tailIH enums src dst slot replacement _ live t
      constructor <;> intro mapped input out typed
      · cases typed with
        | cons chosen here tail =>
          rename_i vals
          have count := matches_length chosen
          have padded := manyForward mapped live vals (by simpa only [count] using elevated)
          have comp := headIH enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
            (slot+binderCount pat) raised _ (prefixLive enums dst vals live)
            (by simpa [count,Nat.add_comm] using h)
          exact ArmsTyping.cons chosen (comp.1 (by simpa only [count] using padded) _ _ here)
            (later.1 mapped _ _ tail)
      · cases typed with
        | cons chosen here tail =>
          rename_i vals
          have count := matches_length chosen
          have padded := manyBackward mapped live vals (by simpa only [count] using elevated)
          have comp := headIH enums (vals.map Binding.mono++src) (vals.map Binding.mono++dst)
            (slot+binderCount pat) raised _ (prefixLive enums dst vals live)
            (by simpa [count,Nat.add_comm] using h)
          exact ArmsTyping.cons chosen (comp.2 (by simpa only [count] using padded) _ _ here)
            (later.2 mapped _ _ tail)
  case mk => intro _ _ ih; exact ih
  case mk => intro _ _ ih; exact ih

abbrev splice := spliceMode false
abbrev ReadsForward := ModeForward false
abbrev ReadsBackward := ModeBackward false
abbrev transfer := transferMode false

end Yulang.Goal.InlineCopy
