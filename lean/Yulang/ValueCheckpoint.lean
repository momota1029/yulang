/-!
# A checkpoint for provisional value selection

Only scalar state may be overwritten. Edge rows may grow at their tail,
and the number of existing rows stays fixed. Tables with arbitrary edits
are part of the saved scalar state. This model does not check the write
set of a particular implementation.
-/
namespace Yulang.ValueCheckpoint

variable {n : Nat} {Values Fixed Result : Type}

structure State (n : Nat) (Values Fixed : Type) where
  rows : Fin n → List Nat
  values : Values
  fixed : Fixed

structure Saved (n : Nat) (Values : Type) where
  lengths : Fin n → Nat
  values : Values

def save (s : State n Values Fixed) : Saved n Values :=
  ⟨fun i => (s.rows i).length, s.values⟩

def restore (old : Saved n Values) (s : State n Values Fixed) : State n Values Fixed :=
  ⟨fun i => (s.rows i).take (old.lengths i), old.values, s.fixed⟩

def Extends (a b : State n Values Fixed) : Prop :=
  a.fixed = b.fixed ∧ ∀ i, ∃ tail, b.rows i = a.rows i ++ tail

theorem rollback {a b : State n Values Fixed} (ok : Extends a b) :
    restore (save a) b = a := by
  have rows : (fun i => (b.rows i).take (a.rows i).length) = a.rows := by
    funext i
    obtain ⟨tail, h⟩ := ok.2 i
    rw [h, List.take_left]
  unfold restore save
  simp only [rows, ← ok.1]

/-- A successful trial only licenses continuation. On a failed trial
replay the diagnostic path. Neither may observe the trial's writes. -/
theorem resume {a b : State n Values Fixed} (ok : Extends a b) (success : Bool)
    (proceed diagnose : State n Values Fixed → Result) :
    (if success then proceed else diagnose) (restore (save a) b) =
      (if success then proceed a else diagnose a) := by
  rw [rollback ok]
  cases success <;> rfl

end Yulang.ValueCheckpoint

/-! A probe and its parent can both keep running. Each slot holds one
version. Fork promotes the source tables too. All edits are extensional.
The backing allocation is private after the first edit until the next fork. -/
namespace Yulang.ValueCheckpoint.Versions

inductive Block (α : Type) where
  | owned (value : α)
  | shared (value : α)

variable {α : Type}

def Block.read : Block α → α
  | .owned a | .shared a => a

def Block.edit (f : α → α) (b : Block α) := Block.owned (f b.read)

abbrev Heap (α : Type) := Nat → Nat → α

inductive Op (α : Type) where
  | fork (src dst : Nat)
  | edit (slot key : Nat) (f : α → α)

def original (h : Heap α) : Op α → Heap α
  | .fork src dst => fun i => if i = dst then h src else h i
  | .edit slot key f => fun i j =>
      if i = slot ∧ j = key then f (h i j) else h i j

def versioned (h : Heap (Block α)) : Op α → Heap (Block α)
  | .fork src dst => fun i j =>
      if i = dst ∨ i = src then .shared (h src j).read else h i j
  | .edit slot key f => fun i j =>
      if i = slot ∧ j = key then (h i j).edit f else h i j

def view (h : Heap (Block α)) : Heap α := fun i j => (h i j).read

theorem step (h : Heap (Block α)) (op : Op α) :
    view (versioned h op) = original (view h) op := by
  funext i j
  cases op with
  | fork src dst =>
    by_cases hd : i = dst
    · simp [view, versioned, original, hd, Block.read]
    by_cases hs : i = src
    · subst i
      simp [view, versioned, original, hd, Block.read]
    simp [view, versioned, original, hd, hs]
  | edit slot key f =>
    by_cases he : i = slot ∧ j = key <;>
      simp [view, versioned, original, he, Block.edit, Block.read]

theorem trace (h : Heap (Block α)) (ops : List (Op α)) :
    view (ops.foldl versioned h) = ops.foldl original (view h) := by
  induction ops generalizing h with
  | nil => rfl
  | cons op tail ih => simp only [List.foldl_cons, ih, step]

/-- Upper bound on payload copied before the next fork. A uniquely
owned frozen buffer may cost less. -/
def copied (size : α → Nat) : Block α → List (α → α) → Nat
  | _, [] => 0
  | b, f :: fs =>
    (match b with | .shared a => size a | .owned _ => 0) + copied size (b.edit f) fs

theorem local_edits (size : α → Nat) (x : α) (fs : List (α → α)) :
    copied size (.owned x) fs = 0 := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => simp [copied, Block.edit, Block.read, ih]

theorem first_edit (size : α → Nat) (x : α) (f : α → α) (fs : List (α → α)) :
    copied size (.shared x) (f :: fs) = size x := by
  simp [copied, Block.edit, local_edits]

end Yulang.ValueCheckpoint.Versions
