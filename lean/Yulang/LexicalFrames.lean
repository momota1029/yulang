/-! Cloning a lexical environment saves its table of names. A branch can
    subsequently edit either frame. The shared implementation chooses a
    destination cell for each edit: the original cell when exclusively
    held, or a cell unused by other frames when the table is shared.

    Table abstracts the entire binding map, including order-sensitive
    operations on its contents. A frame discarded by the compiler need
    not retain a live cell: detach it with a copy of an empty frame. -/
namespace Yulang.LexicalFrames

variable {Table : Type}

inductive Action (Table : Type) where
  | copy (source target : Nat)
  | edit (target cell : Nat) (change : Table → Table)

structure Shared (Table : Type) where
  atCell : Nat → Nat
  contents : Nat → Table

def eager (a : Action Table) (tables : Nat → Table) (i : Nat) : Table :=
  match a with
  | .copy src dst => if i = dst then tables src else tables i
  | .edit dst _ change => if i = dst then change (tables dst) else tables i

def step (a : Action Table) (s : Shared Table) : Shared Table :=
  match a with
  | .copy src dst =>
    { s with atCell := fun i => if i = dst then s.atCell src else s.atCell i }
  | .edit dst cell change =>
    { atCell := fun i => if i = dst then cell else s.atCell i
      contents := fun k => if k = cell then change (s.contents (s.atCell dst)) else s.contents k }

def Exclusive (s : Shared Table) : Action Table → Prop
  | .copy .. => True
  | .edit dst cell _ => ∀ i, i ≠ dst → s.atCell i ≠ cell

def Valid (s : Shared Table) : List (Action Table) → Prop
  | [] => True
  | a :: rest => Exclusive s a ∧ Valid (step a s) rest

def Reads (s : Shared Table) (tables : Nat → Table) : Prop :=
  ∀ i, s.contents (s.atCell i) = tables i

theorem preserve {s : Shared Table} {tables : Nat → Table} {a : Action Table}
    (h : Reads s tables) (ok : Exclusive s a) : Reads (step a s) (eager a tables) := by
  intro i
  cases a with
  | copy src dst =>
    change s.contents (if i = dst then s.atCell src else s.atCell i) =
      if i = dst then tables src else tables i
    by_cases eq : i = dst
    · rw [ite_eq_left eq, ite_eq_left eq, h src]
    · rw [ite_eq_right eq, ite_eq_right eq, h i]
  | edit dst cell change =>
    let write := fun k => if k = cell then change (s.contents (s.atCell dst)) else s.contents k
    change write (if i = dst then cell else s.atCell i) =
      if i = dst then change (tables dst) else tables i
    by_cases eq : i = dst
    · rw [ite_eq_left eq, ite_eq_left eq]
      exact (ite_eq_left (Eq.refl cell)).trans (congrArg change (h dst))
    · rw [ite_eq_right eq, ite_eq_right eq]
      exact (ite_eq_right (ok i eq)).trans (h i)

/-- Any finite sequence of copies and exclusively targeted edits preserves
    the table seen by every frame, including all suspended continuations. -/
theorem equivalent {s : Shared Table} {tables : Nat → Table}
    (actions : List (Action Table)) (h : Reads s tables) (ok : Valid s actions) :
    Reads (actions.foldl (fun t a => step a t) s)
      (actions.foldl (fun t a => eager a t) tables) := by
  induction actions generalizing s tables with
  | nil => exact h
  | cons a rest ih => exact ih (preserve h ok.1) ok.2

end Yulang.LexicalFrames
