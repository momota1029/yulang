import Fresh.IntervalNamed

/-! Source requests carry the position of their origin. In the machine
    they carry offsets relative to the current position. A coordinate
    is a lexical boundary, and balances are signed, with no depth cap. -/
namespace Fresh.Effect

/-- Runtime selection uses the nominal act and operation. The argument
    interval belongs to the static row, not this dispatch key. -/
structure Key where
  parent : Nat
  op : Nat
  deriving DecidableEq, Repr

inductive Permission where
  | hidden
  | only (parents : List Nat)
  | glob
  deriving Repr

def Permission.allows : Permission → Key → Bool
  | .hidden, _ => false
  | .only parents, k => decide (k.parent ∈ parents)
  | .glob, _ => true

abbrev Zone (n : Nat) := Key → Fin n → Int

def root : Zone n := fun _ _ => 0

structure Mark (n : Nat) where
  key : Key
  weight : Fin n → Int

theorem Mark.ext {x y : Mark n} (key : x.key = y.key) (eq : ∀ i, x.weight i = y.weight i) :
    x = y := by
  cases x; cases y
  simp only [Mark.mk.injEq]; exact ⟨key,funext eq⟩

instance : DecidableEq (Mark n) := fun x y =>
  if e : x.key = y.key ∧ ∀ i, x.weight i = y.weight i then isTrue (Mark.ext e.1 e.2)
  else isFalse fun h => e (by subst y; exact ⟨rfl,fun _ => rfl⟩)

def origin (p : Zone n) (k : Key) : Mark n := ⟨k,p k⟩

def raw (k : Key) : Mark n := origin root k

def move (p q : Zone n) (x : Mark n) : Mark n :=
  ⟨x.key,fun i => x.weight i + p x.key i - q x.key i⟩

/-- Entering this zone gives a denied caller request weight +1.
    Returning to its caller subtracts one, including below zero. -/
def enter (p : Zone n) (b : Fin n) (mask : Permission) : Zone n :=
  fun k i => if i = b ∧ mask.allows k = false then p k i - 1 else p k i

variable {n : Nat} (p q r : Zone n) (x : Mark n)

@[simp] theorem move_self : move p p x = x := by
  refine Mark.ext rfl ?_
  intro i
  simp [move]

theorem move_comp : move q r (move p q x) = move p r x := by
  refine Mark.ext rfl ?_
  intro i
  simp only [move]
  omega

@[simp] theorem roundtrip : move q p (move p q x) = x := by
  rw [move_comp,move_self]

theorem move_injective {x y : Mark n} (h : move p q x = move p q y) : x = y := by
  simpa only [roundtrip] using congrArg (move q p) h

@[simp] theorem relative (k) : move root p (origin p k) = raw k := by
  refine Mark.ext rfl ?_
  intro i
  simp [move,root,origin,raw]

theorem dispatch_iff (k) : move root p x = raw k ↔ x = origin p k := by
  rw [← relative p k]
  exact ⟨move_injective _ _,congrArg _⟩

theorem shift (b mask i) :
    (move p (enter p b mask) x).weight i =
      if i = b ∧ mask.allows x.key = false then x.weight i + 1 else x.weight i := by
  simp only [move,enter]
  split <;> omega

theorem debt (b mask i) :
    (move (enter p b mask) p x).weight i =
      if i = b ∧ mask.allows x.key = false then x.weight i - 1 else x.weight i := by
  simp only [move,enter]
  split <;> omega

theorem permitted (b mask) (ok : mask.allows x.key = true) :
    move p (enter p b mask) x = x := by
  refine Mark.ext rfl ?_
  intro i
  simp [shift,ok]

theorem denied (b mask) (no : mask.allows x.key = false) (fresh : x.weight b = 0) (k) :
    move p (enter p b mask) x ≠ raw k := by
  intro h
  have atB := congrArg (fun y => y.weight b) h
  simp [shift,no,fresh,raw,origin,root] at atB

theorem visible_exact (k b mask) :
    origin p k = origin (enter p b mask) k ↔ mask.allows k = true := by
  constructor
  · intro eq
    have h := congrArg (fun y => y.weight b) eq
    cases e : mask.allows k with
    | true => rfl
    | false => simp [origin,enter,e] at h; omega
  · intro yes
    refine Mark.ext rfl ?_
    intro i
    simp [origin,enter,yes]

end Fresh.Effect
