import Yulang.RowExpression

/-! Pure row producers and two local implementation refinements.
    The search here is the finite true-first collector in §5.8.
    There is no claim about arbitrary resumed code or the once queue. -/
namespace Yulang.OrderedLoops

variable {A B : Type}

theorem seed_eq (f : A → B) (x : A) (xs : List A) :
    f x :: xs.map f = (x :: xs).map f := rfl

def answers (keep : A → Bool) (f : A → B) : List A → List B
  | [] => []
  | x :: xs => (if keep x then [f x] else []) ++ answers keep f xs

theorem answers_eq (keep : A → Bool) (f : A → B) (xs : List A) :
    answers keep f xs = (xs.filter keep).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [answers, h, ih]

-- Evidence is an index into a fixed clause table, never an activation.
-- Only an active and visible frame may consult it. A re-dispatch with a
-- nonzero start skips already tried clauses, even in the same frame.
abbrev Table := Nat → List Nat

def lookup (t : Table) (owner op start : Nat) :=
  ((t owner).zipIdx.drop start).find? (fun p => p.1 == op)

def probe (t : Table) (active visible : Bool) (owner op start : Nat) :=
  if active && visible then lookup t owner op start else none

def pass (t : Table) (active visible : Bool) (candidate owner op start : Nat)
    (hint : Option (Nat × Nat)) :=
  if active && visible then
    if candidate = owner ∧ start = 0 then hint else lookup t owner op start
  else none

theorem pass_eq (t : Table) (active visible : Bool) (candidate owner op start : Nat) :
    pass t active visible candidate owner op start (lookup t candidate op 0) =
      probe t active visible owner op start := by
  unfold pass probe
  split
  · split
    next h => rw [h.1, h.2]
    next => rfl
  · rfl

-- Logical contents of a builder that appends into a cleared buffer.
-- A retained snapshot forces a separate buffer. Ownership and capacity
-- tests are runtime obligations, not consequences of this equality.
def fill (buf : Array A) (xs : List A) := xs.foldl Array.push buf

theorem fill_eq (buf : Array A) (xs : List A) :
    (fill buf xs).toList = buf.toList ++ xs := by
  simp [fill]

def recycle (old : Array A) (fresh : List A) (shared : Bool) :=
  if shared then (fill #[] fresh, some old)
  else (fill (old.extract 0 0) fresh, none)

theorem recycle_eq (old : Array A) (fresh : List A) (shared : Bool) :
    (recycle old fresh shared).1.toList = fresh ∧
    (recycle old fresh shared).2 = if shared then some old else none := by
  cases shared <;> simp [recycle, fill_eq]

end Yulang.OrderedLoops
