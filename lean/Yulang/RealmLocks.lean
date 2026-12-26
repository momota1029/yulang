import Yulang.Reexports

/-! §2.6. The resolver supplies a complete set of reachable dependencies for
one entry, including transitive dependencies. A version rank and a digest are
abstract inputs. The host reports whether checking, execution (when needed)
and publication succeeded. -/
namespace Yulang.RealmLocks

open UnifiedInference.QualifiedExecution.Reexports (Table read)

/-- A route selects one band. A public lookup cannot fall back to a lexical
declaration when the selected table contains only a band-private name. -/
def lookup (selected : Option Table) (name : Nat) : Option Nat := do
  let table ← selected
  read table true name

theorem publicOnly (t : Table) (k i : Nat) :
    lookup (some t) k = some i ↔
      ∃ e, t k = some e ∧ e.wide = true ∧ e.origin = i := by
  cases h : t k with
  | none => simp [lookup, UnifiedInference.QualifiedExecution.Reexports.read, h]
  | some e =>
    cases hw : e.wide <;> simp [lookup, UnifiedInference.QualifiedExecution.Reexports.read, h, hw]

/-- The caller keeps just the installed releases matching the requested
prefix or exact version. The version order is represented by a rank. -/
structure Candidate where
  stable : Bool
  rank : Nat

def Candidate.atMost (a b : Candidate) : Prop :=
  (a.stable = true → b.stable = true) ∧ (a.stable = b.stable → a.rank ≤ b.rank)

private theorem trans {a b c : Candidate} (ab : a.atMost b) (bc : b.atMost c) :
    a.atMost c := by
  refine ⟨fun h => bc.1 (ab.1 h), fun h => ?_⟩
  have eq : a.stable = b.stable := by
    have x := ab.1
    have y := bc.1
    cases ha : a.stable <;> cases hb : b.stable <;> grind
  exact Nat.le_trans (ab.2 eq) (bc.2 (eq.symm.trans h))

def better (a b : Candidate) : Candidate :=
  if a.stable = b.stable then
    if b.rank < a.rank then a else b
  else if a.stable then a else b

private theorem better_spec (a b : Candidate) :
    (better a b = a ∨ better a b = b) ∧ a.atMost (better a b) ∧ b.atMost (better a b) := by
  unfold better Candidate.atMost
  split <;> split <;> grind

def select (head : Candidate) (rest : List Candidate) : Candidate :=
  rest.foldl better head

/-- The selected candidate occurs in the input. If any stable release is
eligible the result is stable, and within its class it has maximal rank. -/
theorem bestAvailable (head : Candidate) (rest : List Candidate) :
    select head rest ∈ head :: rest ∧
    ∀ v ∈ head :: rest, v.atMost (select head rest) := by
  induction rest generalizing head with
  | nil => simp [select, Candidate.atMost]
  | cons x xs ih =>
    obtain ⟨either, h, t⟩ := better_spec head x
    obtain ⟨member, bound⟩ := ih (better head x)
    change select (better head x) xs ∈ head :: x :: xs ∧
      ∀ v ∈ head :: x :: xs, v.atMost (select (better head x) xs)
    constructor
    · simp only [List.mem_cons] at member ⊢
      grind
    · have step := bound _ (List.mem_cons_self ..)
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact trans h step
      rcases List.mem_cons.mp hv with rfl | hv
      · exact trans t step
      exact bound _ (List.mem_cons_of_mem _ hv)

structure Pin where
  version : Nat
  digest : Nat
  deriving DecidableEq

/-- The caller relates a candidate to the old pin of the same realm.
A changed source request can select an older version, but cannot redefine it. -/
structure Choice where
  old : Option Pin
  next : Pin
  changed : Bool
  update : Bool

def accepts (c : Choice) : Bool :=
  match c.old with
  | none => true
  | some p =>
    if c.next.version = p.version then decide (c.next.digest = p.digest)
    else c.changed || (c.update && decide (p.version < c.next.version))

theorem unchangedVersion (c : Choice) (p : Pin) (prior : c.old = some p)
    (same : c.next.version = p.version) :
    accepts c = true ↔ c.next.digest = p.digest := by
  simp [accepts, prior, same]

theorem noDowngrade (c : Choice) (p : Pin) (prior : c.old = some p)
    (fixed : c.changed = false) (ok : accepts c = true) :
    p.version ≤ c.next.version := by
  by_cases same : c.next.version = p.version
  · exact Nat.le_of_eq same.symm
  · simp [accepts, prior, same, fixed] at ok
    exact Nat.le_of_lt ok.2

/-- An absent record is distinct from an entry with no dependencies. -/
abbrev Lock := Nat → Option (List Pin)

def save (before : Lock) (entry : Nat) (choices : List Choice)
    (optIn success : Bool) : Lock :=
  if success && (optIn || (before entry).isSome) && choices.all accepts then
    fun k => if k = entry then some (choices.map Choice.next) else before k
  else before

theorem otherEntry (before : Lock) (entry k : Nat) (other : k ≠ entry)
    (choices : List Choice) (optIn success : Bool) :
    save before entry choices optIn success k = before k := by
  unfold save
  split <;> simp [other]

theorem failed (before : Lock) (entry : Nat) (choices : List Choice) (optIn : Bool) :
    save before entry choices optIn false = before := by
  simp [save]

theorem mismatch (before : Lock) (entry : Nat) (choices : List Choice)
    (optIn success : Bool) (c : Choice) (used : c ∈ choices) (p : Pin)
    (prior : c.old = some p) (same : c.next.version = p.version)
    (different : c.next.digest ≠ p.digest) :
    save before entry choices optIn success = before := by
  unfold save
  split
  · rename_i accepted
    have h := (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp accepted).2) c used
    exact False.elim (different ((unchangedVersion c p prior same).mp h))
  · rfl

theorem keptEmpty (before : Lock) (entry : Nat) (pins : List Pin)
    (locked : before entry = some pins) :
    save before entry [] false true entry = some [] := by
  simp [save, locked]

theorem untracked (before : Lock) (entry : Nat) (xs : List Choice)
    (absent : before entry = none) :
    save before entry xs false true = before := by
  simp [save, absent]

theorem commitAll (before : Lock) (entry : Nat) (xs : List Choice)
    (valid : xs.all accepts = true) :
    save before entry xs true true entry = some (xs.map Choice.next) := by
  simp [save, valid]

private theorem localEntry (a b : Lock) (entry : Nat) (xs : List Choice)
    (optIn success : Bool) (same : a entry = b entry) :
    save a entry xs optIn success entry = save b entry xs optIn success entry := by
  unfold save
  rw [same]
  split <;> simp [same]

/-- For fixed resolution and publication outcomes on different entries, the
order of the two writes cannot affect the resulting book. The host must
merge under the directory lock for each write, not replace a stale book. -/
theorem independent (l : Lock) (a b : Nat) (apart : a ≠ b)
    (xs ys : List Choice) (o p s t : Bool) :
    save (save l a xs o s) b ys p t = save (save l b ys p t) a xs o s := by
  funext k
  by_cases ha : k = a
  · subst k
    rw [otherEntry _ b a apart]
    exact localEntry _ _ _ _ _ _ (otherEntry l b a apart ys p t).symm
  by_cases hb : k = b
  · subst k
    rw [otherEntry _ a b apart.symm]
    exact localEntry _ _ _ _ _ _ (otherEntry l a b apart.symm xs o s)
  rw [otherEntry _ b k hb, otherEntry _ a k ha, otherEntry _ a k ha, otherEntry _ b k hb]

end Yulang.RealmLocks
