import Std

/-!
# Ordered support for value bounds and annotations

Maintain independent sets of possible upper bounds and possible annotations.
A saved bit is only permission to read a port. It can survive rollback or
reuse of that number. All tests use the current data and the current size.
-/
namespace Yulang.UnifiedInference.BoundSupport

abbrev Bits := Nat → Bool

def indices (n : Nat) (bits : Bits) := (List.range n).filter bits

def Covers (n : Nat) (live bits : Bits) :=
  ∀ i, i < n → live i = true → bits i = true

variable {n k : Nat} {live bits next saved : Bits}

/-- The iterator may use any word representation. Its contract is
strictly increasing order and exact membership below the current size. -/
theorem ordered {xs : List Nat} (sorted : xs.Pairwise (· < ·))
    (mem : ∀ i, i ∈ xs ↔ i < n ∧ bits i = true) : xs = indices n bits := by
  have asc : (indices n bits).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter bits
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (Nat.lt_asymm h g).elim) sorted asc
  apply (List.perm_ext_iff_of_nodup (sorted.imp Nat.ne_of_lt) (asc.imp Nat.ne_of_lt)).mpr
  intro i
  simp [mem, indices]

/-- Rechecking the live observation removes stale bits in place. -/
theorem Covers.select (ok : Covers n live bits) (test : Bits)
    (needs : ∀ i, test i = true → live i = true) :
    (indices n bits).filter test = (List.range n).filter test := by
  unfold indices
  rw [List.filter_filter]
  apply List.filter_congr
  intro i hi
  cases ht : test i with
  | false => simp
  | true => simp [ok i (List.mem_range.mp hi) (needs i ht)]

def mark (bits : Bits) (i : Nat) : Bits := fun j => bits j || decide (j = i)

/-- Numbering bits from the least significant end works at any positive
word width. Missing words can be represented by zero. -/
def read {w : Nat} (words : Nat → BitVec w) : Bits :=
  fun i => (words (i / w)).getLsbD (i % w)

def write {w : Nat} (words : Nat → BitVec w) (i : Nat) (k : Nat) : BitVec w :=
  if k = i / w then words k ||| (1#w <<< (i % w)) else words k

theorem read_write {w : Nat} (pos : 0 < w) (words : Nat → BitVec w) (i : Nat) :
    read (write words i) = mark (read words) i := by
  funext j
  by_cases same : j / w = i / w
  · have eq : j = i ↔ j % w = i % w := by
      constructor
      · intro h; rw [h]
      · intro h
        have part := Nat.div_add_mod j w
        rw [same, h, Nat.div_add_mod] at part
        exact part.symm
    simp only [read, write, same, ↓reduceIte, mark, BitVec.getLsbD_or]
    apply congrArg (fun b => (words (i / w)).getLsbD (j % w) || b)
    apply Bool.eq_iff_iff.mpr
    have hj := Nat.mod_lt j pos
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, eq]
    omega
  · have ne : j ≠ i := fun h => same (by rw [h])
    simp [read, write, same, mark, ne]

/-- A newly occupied position must be marked even if it has no incoming
edges. Other positions can lose or change values while staying covered. -/
theorem Covers.insert (ok : Covers n live bits) (i : Nat)
    (unchanged : ∀ j, j < n → j ≠ i → next j = true → live j = true) :
    Covers n next (mark bits i) := by
  intro j hj h
  by_cases eq : j = i
  · simp [mark, eq]
  · simp [mark, ok j hj (unchanged j hj eq h)]

/-- Appending empty ports needs no bits. Old out-of-range marks can
be left in place and will be checked against the new data. -/
theorem Covers.extend (ok : Covers n live bits)
    (old : ∀ i, i < k → next i = true → i < n ∧ live i = true) :
    Covers k next bits := by
  intro i hi h
  exact ok i (old i hi h).1 (old i hi h).2

/-- Restoring a snapshot (or a prefix of it) works with any superset
of the saved marks, including all marks made since the snapshot. -/
theorem Covers.restore (ok : Covers n live saved) (shorter : k ≤ n)
    (kept : ∀ i, i < k → saved i = true → bits i = true) :
    Covers k live bits := by
  intro i hi h
  exact kept i hi (ok i (Nat.lt_of_lt_of_le hi shorter) h)

structure Port (B : Type) where
  lower : B
  upper : Option B
  top : Bool
  annotated : Bool

variable {B : Type} {ports : Nat → Port B}

def capped (p : Nat → Port B) (i : Nat) : Bool := (p i).upper.isSome
def annotated (p : Nat → Port B) (i : Nat) : Bool := (p i).annotated

/-- The complete list of current caps, including sinks. In particular
a raw noncanonical mask at a sink still affects resumability. -/
theorem caps (ok : Covers n (capped ports) bits) :
    (indices n bits).filter (capped ports) = (List.range n).filter (capped ports) :=
  ok.select _ (fun _ h => h)

/-- 'send' includes the ordinary adjacency guard or the replay override.
Stack insertion order is preserved even for noncanonical masks. -/
theorem senders (ok : Covers n (capped ports) bits) (send : Bits) :
    (indices n bits).filter (fun i => capped ports i && send i) =
      (List.range n).filter (fun i => capped ports i && send i) :=
  ok.select _ (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1)

def rejected (accept : B → B → Bool) (checkTop : Bool) (p : Nat → Port B) (i : Nat) : Bool :=
  match (p i).upper with
  | none => false
  | some u => (checkTop && (p i).top) || !accept (p i).lower u

/-- The ordinary rejection includes the top flag. For the secondary
effect diagnostic only the lower comparison is used. No monotonicity
of that comparison is required. -/
theorem first_failure (ok : Covers n (capped ports) bits)
    (accept : B → B → Bool) (checkTop : Bool) :
    (indices n bits).find? (rejected accept checkTop ports) =
      (List.range n).find? (rejected accept checkTop ports) := by
  rw [← List.head?_filter, ← List.head?_filter, ok.select]
  intro i
  cases h : (ports i).upper <;> simp [rejected, capped, h]

/-- The cut is applied after successful validation and demand tracing.
An annotated top may have no scalar upper bound. -/
theorem annotations (ok : Covers n (annotated ports) bits) :
    (indices n bits).filter (annotated ports) = (List.range n).filter (annotated ports) :=
  ok.select _ (fun _ h => h)

end Yulang.UnifiedInference.BoundSupport
