import Fresh.Primitive

/-!
# Scalar results in a check-only call graph (§§3.3, 3.6, 4.1, 6.3)

The inputs of this fragment have fixed, exact scalar tags. A literal and
a read can have the same tag. There are no inferred cells, weak links,
captures, effects, external writes, user conversions or recursive edges.
Primitive signatures and call targets have already been selected. Each
branch has an else arm and a successful join has a single exact tag.
A mismatch in this restricted checker can require ordinary inference
(e.g. a union of branch results) in the full language.

Only the result tag or the first diagnostic is observable. We assume that
a new private read has its declared tag and that no later check observes
its register number or payload. This does not justify using a placeholder
during execution. Extracting this fragment from Rust and verifying the
private register and dictionary conditions are separate obligations.
-/
namespace Yulang.ScalarCheckDAG
open Fresh (Base)

/-- The payload token distinguishes constants without evaluating them. -/
inductive Leaf where
  | literal (type : Base) (token : Nat)
  | read (type : Base) (slot : Nat)

def Leaf.tag : Leaf → Base
  | .literal b _ | .read b _ => b

inductive Failure where
  | mismatch (site : Nat)
  | depth (site : Nat)

abbrev Outcome := Except Failure Base

/-- A resolved arithmetic dictionary fixes both the input domain and the
result, e.g. int division returns rat. Primitive comparisons return bool. -/
inductive Op where
  | arithmetic (domain result : Base)
  | comparison (domain : Base)

def Op.check (site : Nat) (op : Op) (a b : Base) : Outcome :=
  let (domain, result) := match op with
    | .arithmetic t r => (t, r)
    | .comparison t => (t, Base.bool)
  if a.below domain && b.below domain then .ok result else .error (.mismatch site)

/-- Calls can only name earlier definitions. Arguments are evaluated by
successive lets before entry. A let prepends its result to the slot list. -/
inductive Body (n : Nat) where
  | slot (site i : Nat)
  | literal (b : Base)
  | binary (site : Nat) (op : Op) (left right : Body n)
  | branch (site : Nat) (test yes no : Body n)
  | bind (value rest : Body n)
  | call (site : Nat) (target : Fin n) (slots : List Nat)

structure Procedure where
  frames : Nat
  check : Nat → List Base → Outcome

variable {n : Nat}

abbrev Env (n : Nat) := Fin n → Procedure

def Body.frames (env : Env n) : Body n → Nat
  | .slot .. | .literal .. => 0
  | .binary _ _ a b | .bind a b => max (a.frames env) (b.frames env)
  | .branch _ c a b => max (c.frames env) (max (a.frames env) (b.frames env))
  | .call _ f _ => (env f).frames

/-- Check both arms in source order, even for a constant guard. A failed
guard, operand or argument stops at its own site. -/
def Body.check (env : Env n) (d : Nat) : Body n → List Base → Outcome
  | .slot site i, xs =>
      match xs[i]? with
      | none => .error (.mismatch site)
      | some b => .ok b
  | .literal b, _ => .ok b
  | .binary site op a b, xs => (a.check env d xs).bind fun l =>
      (b.check env d xs).bind fun r => op.check site l r
  | .bind a b, xs => (a.check env d xs).bind fun v => b.check env d (v :: xs)
  | .branch site c a b, xs => (c.check env d xs).bind fun t =>
      if t = .bool then
        (a.check env d xs).bind fun l => (b.check env d xs).bind fun r =>
          if l = r then .ok l else .error (.mismatch site)
      else .error (.mismatch site)
  | .call site f slots, xs =>
      match slots.mapM (fun i => xs[i]?) with
      | none => .error (.mismatch site)
      | some args => (env f).check d args

def Body.enter (env : Env n) (site arity : Nat) (body : Body n) : Procedure where
  frames := body.frames env + 1
  check := fun
    | 0, _ => .error (.depth site)
    | d + 1, xs => if xs.length = arity then body.check env d xs else .error (.mismatch site)

inductive Program : Nat → Type where
  | empty : Program 0
  | add {n : Nat} (earlier : Program n) (site arity : Nat) (body : Body n) : Program (n + 1)

def Program.expand : {n : Nat} → Program n → Env n
  | _, .empty => Fin.elim0
  | _, .add p site arity body =>
    Fin.cases (body.enter p.expand site arity) p.expand

/-- Only successful observations justify reuse. The recording run can
have a different frame budget from the later use. -/
def Preserves (first later : Outcome) : Prop :=
  ∀ b, first = .ok b → later = .ok b

private theorem unchanged (r : Outcome) : Preserves r r := fun _ h => h

private theorem Preserves.bind {a b : Outcome} {f g : Base → Outcome}
    (left : Preserves a b) (rest : ∀ x, Preserves (f x) (g x)) :
    Preserves (a.bind f) (b.bind g) := by
  cases a with
  | error => intro _ h; contradiction
  | ok v => rw [left v rfl]; exact rest v

def Repeatable (p : Procedure) : Prop :=
  ∀ first later xs, p.frames ≤ later → Preserves (p.check first xs) (p.check later xs)

theorem body_replay (env : Env n) (earlier : ∀ i, Repeatable (env i))
    (first later : Nat) (body : Body n) (xs : List Base) (fits : body.frames env ≤ later) :
    Preserves (body.check env first xs) (body.check env later xs) := by
  induction body generalizing xs with
  | slot | literal => exact unchanged _
  | binary _ _ _ _ il ir =>
    rw [Body.frames, Nat.max_le] at fits
    simp only [Body.check]
    exact (il xs fits.1).bind fun _ => (ir xs fits.2).bind fun _ => unchanged _
  | bind _ _ il ir =>
    rw [Body.frames, Nat.max_le] at fits
    simp only [Body.check]
    exact (il xs fits.1).bind fun x => ir (x :: xs) fits.2
  | branch _ _ _ _ ic il ir =>
    rw [Body.frames, Nat.max_le, Nat.max_le] at fits
    simp only [Body.check]
    apply (ic xs fits.1).bind
    intro t
    split
    · exact (il xs fits.2.1).bind fun _ => (ir xs fits.2.2).bind fun _ => unchanged _
    · exact unchanged _
  | call _ f _ =>
    simp only [Body.check]
    split
    · exact unchanged _
    · exact earlier f first later _ fits

theorem table_replay (p : Program n) (i : Fin n) : Repeatable (p.expand i) := by
  induction p with
  | empty => exact Fin.elim0 i
  | add p site arity body ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    intro first later xs fits
    simp only [Program.expand, Fin.cases_zero, Body.enter] at fits ⊢
    cases later with
    | zero => cases fits
    | succ later =>
      cases first with
      | zero => intro _ h; contradiction
      | succ first =>
        dsimp only
        split
        · exact body_replay p.expand ih first later body xs (Nat.le_of_succ_le_succ fits)
        · exact unchanged _

/-- No input values or old register addresses are retained. -/
structure Summary where
  input : List Base
  output : Base
  frames : Nat

def Summary.Recorded (s : Summary) (p : Procedure) : Prop :=
  s.frames = p.frames ∧ ∃ first, p.check first s.input = .ok s.output

def Procedure.record (p : Procedure) (first : Nat) (actual : List Leaf) : Option Summary :=
  let tags := actual.map Leaf.tag
  match p.check first tags with
  | .ok b => some ⟨tags, b, p.frames⟩
  | .error _ => none

def Summary.read (s : Summary) (next : Nat) : Leaf := .read s.output next

/-- The caller chooses a fresh slot. Its identity is irrelevant to any
consumer that only observes the type. The second call may have different
literal payloads, slot numbers, and even different literal/read forms. -/
theorem read_exact (p : Program n) (i : Fin n) (s : Summary)
    (recorded : s.Recorded (p.expand i)) (xs : List Leaf) (same : xs.map Leaf.tag = s.input)
    (later next : Nat) (fits : s.frames ≤ later) :
    (p.expand i).check later (xs.map Leaf.tag) = .ok (s.read next).tag := by
  obtain ⟨cost, first, checked⟩ := recorded
  rw [same]
  exact table_replay p i first later s.input (cost ▸ fits) s.output checked

/-- A lookup may decline any candidate. A miss or insufficient depth
re-enters the original procedure to preserve the first failing site. -/
abbrev Lookup := List Base → Option Summary

def Sound (lookup : Lookup) (p : Procedure) : Prop :=
  ∀ xs s, lookup xs = some s → s.Recorded p

def dispatch (p : Procedure) (lookup : Lookup) : Procedure where
  frames := p.frames
  check := fun d xs =>
    match lookup xs with
    | some s =>
      if xs = s.input ∧ s.frames ≤ d then .ok s.output else p.check d xs
    | none => p.check d xs

theorem dispatch_exact (p : Procedure) (repeatable : Repeatable p)
    (lookup : Lookup) (valid : Sound lookup p) : dispatch p lookup = p := by
  suffices h : (dispatch p lookup).check = p.check by
    cases p
    exact congrArg (Procedure.mk _) h
  funext d xs
  simp only [dispatch]
  split
  · rename_i s found
    split
    · rename_i h
      obtain ⟨eq, fits⟩ := h
      obtain ⟨cost, first, checked⟩ := valid _ _ found
      rw [eq]
      exact (repeatable first d _ (cost ▸ fits) _ checked).symm
    · rfl
  · rfl

/-- On a miss the body can still hit any number of earlier summaries. -/
def Program.share : {n : Nat} → Program n → (Fin n → Lookup) → Env n
  | _, .empty, _ => Fin.elim0
  | _, .add p site arity body, cache =>
    let earlier := p.share (fun i => cache i.succ)
    Fin.cases (dispatch (body.enter earlier site arity) (cache 0)) earlier

/-- Equality includes errors at later calls as well as successes. The
table can be any collection of successful observations of this program. -/
theorem share_exact (p : Program n) (cache : Fin n → Lookup)
    (valid : ∀ i, Sound (cache i) (p.expand i)) : p.share cache = p.expand := by
  induction p with
  | empty => rfl
  | add p site arity body ih =>
    have head := dispatch_exact _ (table_replay (.add p site arity body) 0) _ (valid 0)
    simp only [Program.expand, Fin.cases_zero] at head
    have tail := ih (fun i => cache i.succ) (fun i => valid i.succ)
    simp only [Program.share, Program.expand, tail, head]

/-- Recording remains sound after a check that itself reused summaries.
There is no need to trust a second copy of the procedure's body. -/
theorem record_shared (p : Program n) (cache : Fin n → Lookup)
    (valid : ∀ i, Sound (cache i) (p.expand i)) (i : Fin n)
    (first : Nat) (xs : List Leaf) (s : Summary)
    (recorded : (p.share cache i).record first xs = some s) :
    s.Recorded (p.expand i) := by
  rw [share_exact p cache valid] at recorded
  simp only [Procedure.record] at recorded
  split at recorded
  · rename_i b checked
    cases recorded
    exact ⟨rfl, first, checked⟩
  · contradiction

namespace Examples

-- if x < 1: x + 2 else: x - 1, with int arithmetic selected.
def shift : Body 0 :=
  .branch 10 (.binary 11 (.comparison .int) (.slot 12 0) (.literal .int))
    (.binary 13 (.arithmetic .int .int) (.slot 14 0) (.literal .int))
    (.binary 15 (.arithmetic .int .int) (.slot 16 0) (.literal .int))

-- The second call is in the other arm of a constant condition.
def both : Program 2 :=
  .add (.add .empty 9 1 shift) 20 2
    (.branch 21 (.literal .bool) (.call 22 0 [0]) (.call 23 0 [1]))

def saved (i : Fin 2) : Lookup := fun _ =>
  if i = 0 then some ⟨[.int, .int], .int, 2⟩ else some ⟨[.int], .int, 1⟩

theorem later_call :
    (both.share saved 0).check 2 [.int, .int] = .ok .int ∧
    (both.share saved 0).check 1 [.int, .int] = .error (.depth 9) ∧
    (both.share saved 0).check 2 [.int, .str] = .error (.mismatch 11) :=
  ⟨rfl, rfl, rfl⟩

end Examples

end Yulang.ScalarCheckDAG
