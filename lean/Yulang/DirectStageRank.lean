import Yulang.DirectStages

/-! Both directions use only the saved offsets. Equal offsets are
distinct omitted entries immediately before the same physical port. -/
namespace Yulang.UnifiedInference.DirectStages

variable {α : Type}

def logical (extra : List (Nat × α)) (i : Nat) : Nat :=
  i + (extra.filter fun p => decide (p.1 ≤ i)).length

def physical (extra : List (Nat × α)) (j : Nat) : Nat :=
  j - (extra.zipIdx.filter fun p => decide (p.1.1 + p.2 < j)).length

-- Positions in the original stream, extended beyond the last port.
private def select : List (Entry α) → Nat → Nat
  | [], i => i
  | .inr _ :: xs, i => select xs i + 1
  | .inl _ :: _, 0 => 0
  | .inl _ :: xs, i+1 => select xs i + 1

private theorem select_eq (xs : List (Entry α)) (s i : Nat) :
    select xs i = i + ((holes s xs).filter fun p => decide (p.1 ≤ s+i)).length := by
  induction xs generalizing s i with
  | nil => simp [select, holes]
  | cons x xs ih =>
    cases x with
    | inr a =>
      rw [select, ih s i]
      simp [holes, Nat.le_add_right, Nat.add_assoc]
    | inl p =>
      cases i with
      | zero => simp [select, holes, offset xs s s (Nat.le_refl s)]
      | succ i =>
        rw [select, ih (s+1) i]
        simp only [holes, Nat.succ_add, Nat.add_succ]

private theorem logical_eq (xs : List (Entry α)) (i : Nat) :
    logical (holes 0 xs) i = select xs i := by
  simpa [logical] using (select_eq xs 0 i).symm

/-- The restored address is the original port, including its tag.
An out-of-range physical address remains out of range. -/
theorem logical_get (xs : List (Entry α)) (i : Nat) :
    xs[logical (holes 0 xs) i]? = (keep xs)[i]?.map Sum.inl := by
  rw [logical_eq]
  induction xs generalizing i with
  | nil => simp [keep]
  | cons x xs ih =>
    cases x with
    | inr a => simp [select, keep, ih]
    | inl p => cases i <;> simp [select, keep, ih]

private theorem count (xs : List (Entry α)) (s k j : Nat) (h : j ≤ xs.length) :
    (keep (xs.take j)).length +
      (((holes s xs).zipIdx k).filter fun p => decide (p.1.1 + p.2 < s+k+j)).length = j := by
  induction xs generalizing s k j with
  | nil => simp at h; simp [h, keep, holes]
  | cons x xs ih =>
    cases j with
    | zero =>
      have empty : (((holes s (x :: xs)).zipIdx k).filter
          fun p => decide (p.1.1 + p.2 < s+k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        rintro ⟨p, l⟩ hp
        have lo := (List.mem_zipIdx hp).1
        have mem : p ∈ holes s (x :: xs) := by
          rw [(List.mem_zipIdx hp).2.2]
          exact List.getElem_mem _
        have off := future _ _ _ mem
        simp; omega
      simp [keep, empty]
    | succ j =>
      have valid : j ≤ xs.length := by simpa using h
      cases x with
      | inl p =>
        have eq := ih (s+1) k j valid
        simp only [List.take_succ_cons, keep, List.length_cons, holes,
          Nat.succ_add, Nat.add_succ] at eq ⊢
        exact congrArg Nat.succ eq
      | inr a =>
        have eq := ih s (k+1) j valid
        simp only [List.take_succ_cons, keep, holes, List.zipIdx_cons, List.filter_cons,
          Nat.succ_add, Nat.add_succ] at eq ⊢
        simp [Nat.lt_succ_of_le (Nat.le_add_right (s+k) j)]
        exact congrArg Nat.succ eq

theorem physical_eq (xs : List (Entry α)) (j : Nat) (h : j ≤ xs.length) :
    physical (holes 0 xs) j = (keep (xs.take j)).length := by
  have eq := count xs 0 0 j h
  simp only [Nat.zero_add] at eq
  unfold physical
  omega

private theorem select_prefix (xs : List (Entry α)) (i : Nat) (h : i ≤ (keep xs).length) :
    select xs i ≤ xs.length ∧ (keep (xs.take (select xs i))).length = i := by
  induction xs generalizing i with
  | nil => simp [keep] at h; simp [select, keep, h]
  | cons x xs ih =>
    cases x with
    | inr a => simpa [select, keep] using ih i h
    | inl p =>
      cases i with
      | zero => simp [select, keep]
      | succ i => simpa [select, keep] using ih i (by simpa [keep] using h)

/-- The one-past-end position works even with trailing omissions. -/
theorem physical_logical (xs : List (Entry α)) (i : Nat) (h : i ≤ (keep xs).length) :
    physical (holes 0 xs) (logical (holes 0 xs) i) = i := by
  obtain ⟨bound, eq⟩ := select_prefix xs i h
  rw [logical_eq, physical_eq _ _ bound, eq]

theorem logical_physical (xs : List (Entry α)) (j : Nat) {p : Option α}
    (h : xs[j]? = some (.inl p)) :
    logical (holes 0 xs) (physical (holes 0 xs) j) = j := by
  have valid := (List.getElem?_eq_some_iff.mp h).choose
  rw [logical_eq, physical_eq _ _ (Nat.le_of_lt valid)]
  induction xs generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => cases x <;> simp_all [keep, select]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have eq := ih j h (Nat.lt_of_succ_lt_succ valid)
      cases x <;> simp [keep, select, eq]

/-- The original address of omission k is its stored offset plus k. -/
theorem hole_get (xs : List (Entry α)) (k i : Nat) {a : α}
    (h : (holes 0 xs)[k]? = some (i, a)) : xs[i+k]? = some (.inr a) := by
  suffices aux : ∀ (s n l : Nat), (holes s xs)[l]? = some (s+n, a) →
      xs[n+l]? = some (.inr a) from aux 0 i k (by simpa using h)
  clear h
  induction xs with
  | nil => simp [holes]
  | cons x xs ih =>
    intro s n l found
    cases x with
    | inl p =>
      rw [holes] at found
      cases n with
      | zero =>
        have lo := future xs (s+1) _ (List.mem_of_getElem? found)
        simp at lo
        omega
      | succ n =>
        rw [Nat.succ_add, List.getElem?_cons_succ]
        apply ih (s+1) n l
        simpa only [Nat.succ_add, Nat.add_succ] using found
    | inr q =>
      cases l with
      | zero =>
        simp [holes] at found
        simp [found.1, found.2]
      | succ l =>
        rw [Nat.add_succ, List.getElem?_cons_succ]
        exact ih s n l found

end Yulang.UnifiedInference.DirectStages

namespace Yulang.UnifiedInference.DirectStages

variable {α : Type}

/-- Pending calls save an index into the ordered omitted declarations.
Later openings can extend the array on either side of a snapshot. -/
theorem pending (prior next : List (Nat × α)) (start : Nat) (a : α) :
    (prior ++ [(start, a)] ++ next)[prior.length]? = some (start, a) := by
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp

theorem fork (prior left right : List (Nat × α)) (i : Nat) (h : i < prior.length) :
    (prior ++ left)[i]? = (prior ++ right)[i]? := by
  rw [List.getElem?_append_left h, List.getElem?_append_left h]

end Yulang.UnifiedInference.DirectStages
