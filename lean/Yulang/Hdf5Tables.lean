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

-- Work with logical coordinates after interpreting the stored axes.
-- A sparse source has an observed zero at every unmentioned position.
abbrev Entry (A : Type) := (Nat × Nat) × Cell A

def sparse (zero : A) (xs : List (Entry A)) : Option (Nat → Nat → Cell A) :=
  if (xs.map Prod.fst).Nodup then
    some fun i j => (xs.lookup (i,j)).getD (.value zero)
  else none

theorem sparse_ok (zero : A) (xs : List (Entry A)) :
    (sparse zero xs).isSome ↔ (xs.map Prod.fst).Nodup := by
  unfold sparse
  split <;> simp_all

theorem sparse_duplicate (zero : A) (a b c : List (Entry A)) (p : Nat × Nat)
    (x y : Cell A) : sparse zero (a ++ (p,x) :: (b ++ (p,y) :: c)) = none := by
  have repeated : ¬ ((a ++ (p,x) :: (b ++ (p,y) :: c)).map Prod.fst).Nodup := by
    intro distinct
    rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at distinct
    exact distinct.2.1.1 (by simp)
  simp only [sparse, repeated, ↓reduceIte]

theorem sparse_stored (zero : A) (xs : List (Entry A)) (i j : Nat) (x : Cell A)
    (ok : (xs.map Prod.fst).Nodup) (mem : ((i,j),x) ∈ xs) :
    (sparse zero xs).map (fun f => f i j) = some x := by
  have found : xs.lookup (i,j) = some x := by
    obtain ⟨before, after, eq⟩ := List.mem_iff_append.mp mem
    rw [eq, List.map_append, List.map_cons, List.nodup_append] at ok
    refine List.lookup_eq_some_iff.mpr ⟨before, after, eq, ?_⟩
    intro entry he
    exact bne_iff_ne.mpr fun same =>
      ok.2.2 (i,j) (List.mem_map.mpr ⟨entry, he, same.symm⟩) (i,j) (by simp) rfl
  simp [sparse, ok, found]

theorem sparse_implicit (zero : A) (xs : List (Entry A)) (i j : Nat)
    (ok : (xs.map Prod.fst).Nodup) (absent : (i,j) ∉ xs.map Prod.fst) :
    (sparse zero xs).map (fun f => f i j) = some (.value zero) := by
  have missing : xs.lookup (i,j) = none := List.lookup_eq_none_iff.mpr fun entry he =>
    bne_iff_ne.mpr fun same => absent (List.mem_map.mpr ⟨entry, he, same.symm⟩)
  simp [sparse, ok, missing]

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
