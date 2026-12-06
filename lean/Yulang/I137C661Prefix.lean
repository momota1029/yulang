import Lean

namespace I137Prefix661

/-- This is deliberately the plain-string/ordinary-comment envelope,
not a scanner for Yumark, quote-count strings or interpolation. -/
inductive Region where
  | code | line | block (extra : Nat) | quoted | escaped
  deriving DecidableEq, Repr

structure State where
  mode : Region
  closes : List Char
  deriving DecidableEq, Repr

inductive Event where
  | plain | endLine | lineOpen | blockOpen | blockClose
  | quote | escape | back
  | push (close : Char) | pop (close : Char)
  | outOfScope
  deriving DecidableEq, Repr

def initial : State := ⟨.code, []⟩

/-- Alphabet recognition touches the original physical characters. A second
character is consumed only by the two-character comment delimiters. -/
def readEvent : Region → Char → List Char → Event × List Char
  | .code, c, cs =>
    if (c = '-' ∧ cs.take 2 = ['-', '-']) ∨
       (c = '"' ∧ cs.take 2 = ['"', '"']) ∨
       (c = '\'' ∧ (cs.head? = some '[' ∨ cs.head? = some '{')) ∨
       (c = '~' ∧ cs.head? = some '"') ∨ c = '`' then (.outOfScope, cs)
    else if c = '/' ∧ cs.head? = some '/' then (.lineOpen, cs.drop 1)
    else if c = '-' ∧ cs.head? = some '-' then (.lineOpen, cs.drop 1)
    else if c = '/' ∧ cs.head? = some '*' then (.blockOpen, cs.drop 1)
    else if c = '*' ∧ cs.head? = some '/' then (.outOfScope, cs)
    else match c with
      | '"' => (.quote, cs)
      | '(' => (.push ')', cs)
      | '[' => (.push ']', cs)
      | '{' => (.push '}', cs)
      | ')' | ']' | '}' => (.pop c, cs)
      | _ => (.plain, cs)
  | .line, c, cs => (if c = '\r' ∨ c = '\n' then .endLine else .plain, cs)
  | .block _, c, cs =>
    if c = '/' ∧ cs.head? = some '*' then (.blockOpen, cs.drop 1)
    else if c = '*' ∧ cs.head? = some '/' then (.blockClose, cs.drop 1)
    else (.plain, cs)
  | .quoted, c, cs =>
    (if c = '%' ∨ c = '\r' ∨ c = '\n' then .outOfScope else
      if c = '"' then .quote else if c = '\\' then .escape else .plain, cs)
  | .escaped, c, cs =>
    (if c = '\r' ∨ c = '\n' then .outOfScope else .back, cs)

/-- The independent stack discipline. In particular comments cannot pop a
code delimiter and code cannot discharge an active block depth. -/
inductive LexStep : State → Event → State → Prop
  | code (s) : LexStep ⟨.code,s⟩ .plain ⟨.code,s⟩
  | beginLine (s) : LexStep ⟨.code,s⟩ .lineOpen ⟨.line,s⟩
  | beginBlock (s) : LexStep ⟨.code,s⟩ .blockOpen ⟨.block 0,s⟩
  | beginString (s) : LexStep ⟨.code,s⟩ .quote ⟨.quoted,s⟩
  | pushClose (s c) : LexStep ⟨.code,s⟩ (.push c) ⟨.code,c::s⟩
  | popClose (s c) : LexStep ⟨.code,c::s⟩ (.pop c) ⟨.code,s⟩
  | line (s) : LexStep ⟨.line,s⟩ .plain ⟨.line,s⟩
  | endLine (s) : LexStep ⟨.line,s⟩ .endLine ⟨.code,s⟩
  | block (s n) : LexStep ⟨.block n,s⟩ .plain ⟨.block n,s⟩
  | deepen (s n) : LexStep ⟨.block n,s⟩ .blockOpen ⟨.block (n+1),s⟩
  | lighten (s n) : LexStep ⟨.block (n+1),s⟩ .blockClose ⟨.block n,s⟩
  | endBlock (s) : LexStep ⟨.block 0,s⟩ .blockClose ⟨.code,s⟩
  | string (s) : LexStep ⟨.quoted,s⟩ .plain ⟨.quoted,s⟩
  | endString (s) : LexStep ⟨.quoted,s⟩ .quote ⟨.code,s⟩
  | escape (s) : LexStep ⟨.quoted,s⟩ .escape ⟨.escaped,s⟩
  | back (s) : LexStep ⟨.escaped,s⟩ .back ⟨.quoted,s⟩

def update : State → Event → Option State
  | ⟨.code,s⟩, .plain => some ⟨.code,s⟩
  | ⟨.code,s⟩, .lineOpen => some ⟨.line,s⟩
  | ⟨.code,s⟩, .blockOpen => some ⟨.block 0,s⟩
  | ⟨.code,s⟩, .quote => some ⟨.quoted,s⟩
  | ⟨.code,s⟩, .push c => some ⟨.code,c::s⟩
  | ⟨.code,x::s⟩, .pop c => if x = c then some ⟨.code,s⟩ else none
  | ⟨.line,s⟩, .plain => some ⟨.line,s⟩
  | ⟨.line,s⟩, .endLine => some ⟨.code,s⟩
  | ⟨.block n,s⟩, .plain => some ⟨.block n,s⟩
  | ⟨.block n,s⟩, .blockOpen => some ⟨.block (n+1),s⟩
  | ⟨.block 0,s⟩, .blockClose => some ⟨.code,s⟩
  | ⟨.block (n+1),s⟩, .blockClose => some ⟨.block n,s⟩
  | ⟨.quoted,s⟩, .plain => some ⟨.quoted,s⟩
  | ⟨.quoted,s⟩, .quote => some ⟨.code,s⟩
  | ⟨.quoted,s⟩, .escape => some ⟨.escaped,s⟩
  | ⟨.escaped,s⟩, .back => some ⟨.quoted,s⟩
  | _, _ => none

theorem step_to_update {s e t} (h : LexStep s e t) : update s e = some t := by
  cases h <;> simp [update]

theorem update_to_step {s e t} (h : update s e = some t) : LexStep s e t := by
  rcases s with ⟨mode,stack⟩
  cases mode <;> cases e <;> simp only [update, Option.some.injEq, reduceCtorEq] at h
  all_goals try (subst t; constructor)
  · cases stack with
    | nil => simp at h
    | cons c cs =>
      simp only at h
      split at h
      · rename_i he
        subst c
        have ht := Option.some.inj h
        subst t
        constructor
      · contradiction
  · rename_i n
    cases n <;> simp only [Option.some.injEq] at h <;> subst t <;> constructor

theorem step_exact {s e t} : update s e = some t ↔ LexStep s e t :=
  ⟨update_to_step, step_to_update⟩

theorem read_remaining_le (m : Region) (c : Char) (cs : List Char) :
    (readEvent m c cs).2.length ≤ cs.length := by
  cases m <;> simp only [readEvent]
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · split
            · simp
            · split <;> simp
  · simp
  · split
    · simp
    · split <;> simp
  · simp
  · simp

inductive Reads : State → List Char → State → Prop
  | done (s) : Reads s [] s
  | next {s t u : State} {c : Char} {cs rest : List Char} {e : Event} :
      readEvent s.mode c cs = (e, rest) →
      LexStep s e t → Reads t rest u → Reads s (c::cs) u

def run : Nat → State → List Char → Option State
  | _, s, [] => some s
  | 0, _, _::_ => none
  | fuel+1, s, c::cs => do
    let (event, suffix) := readEvent s.mode c cs
    let t ← update s event
    run fuel t suffix

theorem run_sound {fuel : Nat} {s : State} {xs : List Char} {t : State}
    (h : run fuel s xs = some t) : Reads s xs t := by
  induction fuel generalizing s xs with
  | zero =>
    cases xs with
    | nil =>
      have e := Option.some.inj h
      subst t
      exact .done _
    | cons c cs => contradiction
  | succ f ih =>
    cases xs with
    | nil =>
      have e := Option.some.inj h
      subst t
      exact .done _
    | cons c cs =>
      unfold run at h
      cases er : readEvent s.mode c cs with
      | mk e r =>
        rw [er] at h
        obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp h
        exact .next er (update_to_step hv) (ih hr)

theorem run_complete {s : State} {xs : List Char} {t : State}
    (h : Reads s xs t) (fuel : Nat) (bound : xs.length ≤ fuel) :
    run fuel s xs = some t := by
  induction h generalizing fuel with
  | done s => cases fuel <;> rfl
  | @next s u v c cs r e he hs _ ih =>
    cases fuel with
    | zero => simp at bound
    | succ f =>
      have shorter := read_remaining_le s.mode c cs
      rw [he] at shorter
      have size : r.length ≤ f := by simp at bound; exact Nat.le_trans shorter bound
      unfold run
      rw [he]
      simp only [step_to_update hs]
      exact ih f size

def incomingRoot (pre : List Char) : Bool :=
  (pre.getLast? == some '\n') && (run pre.length initial pre == some initial)

def RootWritten (pre : List Char) : Prop :=
  pre.getLast? = some '\n' ∧ Reads initial pre initial

theorem root_exact (pre : List Char) : incomingRoot pre = true ↔ RootWritten pre := by
  simp only [incomingRoot, RootWritten, Bool.and_eq_true, beq_iff_eq]
  exact and_congr_right fun _ => ⟨run_sound, fun h => run_complete h _ (Nat.le_refl _)⟩

#print axioms step_exact
#print axioms run_sound
#print axioms run_complete
#print axioms root_exact

end I137Prefix661
