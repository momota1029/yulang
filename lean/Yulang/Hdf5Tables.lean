import Std

/-! Logical rectangular writes, the two sorts of missing cells, and the
    publication boundary for a new table. File encodings, native library
    calls and the state of a concurrent filesystem are outside the model. -/
namespace Yulang.Hdf5Tables

inductive Cell (A : Type) where
  | value : A → Cell A
  | na
  | nan

variable {A : Type}

def pack (zero : A) : Cell A → A × Bool × Bool
  | .value x => (x, false, false)
  | .na => (zero, true, false)
  | .nan => (zero, false, true)

def unpack : A × Bool × Bool → Option (Cell A)
  | (v, false, false) => some (.value v)
  | (_, true, false) => some .na
  | (_, false, true) => some .nan
  | (_, true, true) => none

theorem roundtrip (zero : A) (xs : List (Cell A)) :
    ((xs.map (pack zero)).map unpack) = xs.map some := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [pack, unpack, ih]

abbrev Table (A : Type) := Nat → Nat → Option (Cell A)

structure Area where
  top : Nat
  bottom : Nat
  left : Nat
  right : Nat

def inside (b : Area) (i j : Nat) :=
  b.top ≤ i ∧ i < b.bottom ∧ b.left ≤ j ∧ j < b.right

instance (b : Area) (i j : Nat) : Decidable (inside b i j) := by
  unfold inside; infer_instance

def write (a : Table A) (b : Area) (block : Nat → Nat → Cell A) : Table A :=
  fun i j => if inside b i j then some (block (i - b.top) (j - b.left)) else a i j

theorem read_written (a : Table A) (b : Area) (block : Nat → Nat → Cell A)
    (i j : Nat) (hi : i < b.bottom - b.top) (hj : j < b.right - b.left) :
    write a b block (b.top + i) (b.left + j) = some (block i j) := by
  have member : inside b (b.top + i) (b.left + j) := by unfold inside; omega
  simp [write, member]

theorem read_outside (a : Table A) (b : Area) (block : Nat → Nat → Cell A)
    (i j : Nat) (h : ¬ inside b i j) : write a b block i j = a i j := by
  simp [write, h]

-- An absent cell has never been written. Both .na and .nan are written cells.
def complete (a : Table A) (n p : Nat) :=
  ∀ i j, i < n → j < p → (a i j).isSome

def finish (old : Option (Table A)) (staged : Table A) (n p : Nat)
    (save : Bool) [Decidable (complete staged n p)] : Option (Table A) :=
  if save ∧ old.isNone ∧ complete staged n p then some staged else old

theorem keep_existing (old staged : Table A) (n p : Nat) (save : Bool)
    [Decidable (complete staged n p)] :
    finish (some old) staged n p save = some old := by
  simp [finish]

theorem publish_iff (staged : Table A) (n p : Nat) (save : Bool)
    [Decidable (complete staged n p)] :
    (finish none staged n p save).isSome ↔ save ∧ complete staged n p := by
  unfold finish
  split <;> simp_all

end Yulang.Hdf5Tables
