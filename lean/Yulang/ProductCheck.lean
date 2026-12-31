import Fresh.Primitive

/-!
# Product results of private scalar checks

Extend ScalarCheckDAG's observation of an exact private read. The public
shape is an arbitrary tree of tuples (including the empty tuple). The
lookup of a leaf is partial and paths may describe an arbitrary projection
out of the result. Number only the *distinct* private cells in the result.

The premise on an actual expansion is that these coordinates have the
saved tags, are private, and name distinct slots. It is not a theorem here
that an arbitrary effect-free source term satisfies these conditions.
-/
namespace Yulang.UnifiedInference.ProductCheck

open Fresh (Base)

abbrev Path := List Nat

/-- A finite assignment of private coordinates at the leaves. -/
inductive Tree (α : Type) where
  | read (x : α)
  | empty
  | cons (first rest : Tree α)

variable {α β : Type} {n : Nat}

def Tree.get : Tree α → Path → Option α
  | .read x, [] => some x
  | .cons a _, 0 :: p => a.get p
  | .cons _ b, (i+1) :: p => b.get (i :: p)
  | _, _ => none

def Tree.map (f : α → β) : Tree α → Tree β
  | .read x => .read (f x)
  | .empty => .empty
  | .cons a b => .cons (a.map f) (b.map f)

theorem project (f : α → β) (t : Tree α) (p : Path) :
    (t.map f).get p = (t.get p).map f := by
  induction t generalizing p with
  | read => cases p <;> rfl
  | empty => cases p <;> rfl
  | cons a b ia ib =>
    cases p with
    | nil => rfl
    | cons i p => cases i <;> simp [Tree.get, Tree.map, ia, ib]

structure Read where
  slot : Nat
  tag : Base

/-- External cells have indices below 'start', the first free index. -/
structure Expansion (tag : Fin n → Base) (start : Nat) where
  cell : Fin n → Read
  typed : ∀ i, (cell i).tag = tag i
  privateSlot : ∀ i, start ≤ (cell i).slot
  distinct : ∀ i j, (cell i).slot = (cell j).slot → i = j

def fresh (tag : Fin n → Base) (start : Nat) : Expansion tag start where
  cell i := ⟨start + i.val, tag i⟩
  typed _ := rfl
  privateSlot i := by simp
  distinct i j h := Fin.ext (Nat.add_left_cancel h)

theorem separate (tag : Fin n → Base) {m : Nat} (other : Fin m → Base)
    (start next : Nat) (h : start + n ≤ next) (i : Fin n) (j : Fin m) :
    ((fresh tag start).cell i).slot ≠ ((fresh other next).cell j).slot := by
  simp only [fresh]
  omega

structure View where
  typeAt : Path → Option Base
  shared : Path → Path → Prop
  externalSlot : Path → Nat → Prop

def observe (t : Tree Read) (start : Nat) : View where
  typeAt p := (t.get p).map Read.tag
  shared p q := ∃ a b, t.get p = some a ∧ t.get q = some b ∧ a.slot = b.slot
  externalSlot p k := k < start ∧ ∃ a, t.get p = some a ∧ a.slot = k

def abstractView (t : Tree (Fin n)) (tag : Fin n → Base) : View where
  typeAt p := (t.get p).map tag
  shared p q := ∃ i, t.get p = some i ∧ t.get q = some i
  externalSlot _ _ := False

theorem exact (t : Tree (Fin n)) (tag : Fin n → Base) (start : Nat)
    (e : Expansion tag start) :
    observe (t.map e.cell) start = abstractView t tag := by
  have eq : ∀ i j, (e.cell i).slot = (e.cell j).slot ↔ i = j :=
    fun i j => ⟨e.distinct i j, fun h => by rw [h]⟩
  unfold observe abstractView
  congr 1
  · funext p
    rw [project]
    cases t.get p <;> simp [e.typed]
  · funext p q
    rw [project, project]
    cases t.get p <;> cases t.get q <;> simp [eq, eq_comm]
  · funext p k
    rw [project]
    cases t.get p with
    | none => simp
    | some i => simp; exact fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (e.privateSlot i))

/-- Downstream checks can observe missing paths, exact tags, and aliasing,
but never the absolute numbers of private registers or their payloads. -/
theorem replay {R : Type} (check : View → R) (t : Tree (Fin n))
    (tag : Fin n → Base) (start next : Nat) (e : Expansion tag start) :
    check (observe (t.map e.cell) start) =
      check (observe (t.map (fresh tag next).cell) next) := by
  rw [exact, exact]

end Yulang.UnifiedInference.ProductCheck
