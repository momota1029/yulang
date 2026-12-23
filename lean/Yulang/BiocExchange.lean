import Std

/-! Order and size of serialized records, and rectangular selections.
The elements have already been encoded. No byte encoding or I/O is assumed. -/
namespace Yulang.BiocExchange

variable {A : Type}

-- Completed output blocks and the as-yet unflushed records.
abbrev Buffer (A : Type) := List (List A) × List A

def add (width : Nat) (s : Buffer A) (x : A) : Buffer A :=
  let pending := s.2 ++ [x]
  if pending.length = width then (s.1 ++ [pending], []) else (s.1, pending)

def finish (s : Buffer A) : List (List A) :=
  if s.2.isEmpty then s.1 else s.1 ++ [s.2]

theorem pending_bound (width : Nat) (positive : 0 < width)
    (xs : List A) (s : Buffer A) (h : s.2.length < width) :
    (xs.foldl (add width) s).2.length < width := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [add, List.length_append, List.length_cons, List.length_nil]
    split <;> simp <;> omega

theorem buffer_order (width : Nat) (s : Buffer A) (xs : List A) :
    (finish (xs.foldl (add width) s)).flatten = s.1.flatten ++ s.2 ++ xs := by
  induction xs generalizing s with
  | nil =>
    cases h : s.2 <;> simp [finish, h]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [add]
    split <;> simp [List.append_assoc]

theorem column_order (width : Nat) (header : List A) (columns : List (List A)) :
    let out := columns.foldl (fun s col => col.foldl (add width) s) ([header], [])
    (finish out).flatten = header ++ columns.flatten := by
  have merge (s : Buffer A) :
      columns.foldl (fun t col => col.foldl (add width) t) s =
        columns.flatten.foldl (add width) s := by
    induction columns generalizing s with
    | nil => rfl
    | cons x xs ih => simp [List.foldl_append, ih]
  simp [merge, buffer_order]

theorem block_bounds (width : Nat) (positive : 0 < width) (xs : List A)
    (s : Buffer A) (h : s.2.length < width)
    (done : ∀ b ∈ s.1, b.length = width) :
    ∀ b ∈ finish (xs.foldl (add width) s), 0 < b.length ∧ b.length ≤ width := by
  induction xs generalizing s with
  | nil =>
    rw [List.foldl_nil]
    unfold finish
    split
    · intro b hb
      rw [done b hb]
      exact ⟨positive, Nat.le_refl _⟩
    · rename_i ne
      have empty : s.2 ≠ [] := by simpa using ne
      intro b hb
      rcases List.mem_append.mp hb with hdone | last
      · rw [done b hdone]
        exact ⟨positive, Nat.le_refl _⟩
      · have eq := List.mem_singleton.mp last
        rw [eq]
        exact ⟨List.length_pos_iff.mpr empty, Nat.le_of_lt h⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    · exact pending_bound width positive [x] s h
    · simp only [add]
      split
      · rename_i full
        intro b hb
        rcases List.mem_append.mp hb with hdone | last
        · exact done b hdone
        · rw [List.mem_singleton.mp last, full]
      · exact done

-- Indices of a slice are relative to the logical matrix. A transposed
-- read exchanges both starts and both indices before fetching the value.
def rectangle (m : Nat → Nat → A) (row col i j : Nat) := m (row+i) (col+j)
def swap (m : Nat → Nat → A) (i j : Nat) := m j i

theorem transpose_rectangle (m : Nat → Nat → A) (row col : Nat) :
    rectangle (swap m) row col = swap (rectangle m col row) := rfl

theorem block_rectangle (m : Nat → Nat → A) (row col offset i j : Nat) :
    rectangle m (row + offset) col i j = rectangle m row col (offset + i) j := by
  simp [rectangle, Nat.add_assoc]

-- An ordered input can use the row/value arrays directly. The index
-- cursor for each column advances over its run of equal tags, including
-- the empty runs at either end.
def tags (j : Nat) : List (List A) → List Nat
  | [] => []
  | xs :: more => List.replicate xs.length j ++ tags (j+1) more

def scan (j offset : Nat) : Nat → List Nat → List Nat
  | 0, _ => [offset]
  | n+1, js =>
    let same := fun k => k == j
    let stop := offset + (js.takeWhile same).length
    offset :: scan (j+1) stop n (js.dropWhile same)

def offsets (offset : Nat) : List (List A) → List Nat
  | [] => [offset]
  | col :: cols => offset :: offsets (offset + col.length) cols

private theorem tags_ge (j : Nat) (cols : List (List A)) :
    ∀ k ∈ tags j cols, j ≤ k := by
  induction cols generalizing j with
  | nil => simp [tags]
  | cons col cols ih =>
    intro k hk
    rcases List.mem_append.mp hk with h | h
    · have h' := (List.mem_replicate.mp h).2
      exact Nat.le_of_eq h'.symm
    · exact Nat.le_of_succ_le (ih _ k h)

private theorem split_run (j n : Nat) (js : List Nat) (h : ∀ k ∈ js, j < k) :
    let allTags := List.replicate n j ++ js
    (allTags.takeWhile (· == j)).length = n ∧ allTags.dropWhile (· == j) = js := by
  induction n with
  | zero =>
    cases js with
    | nil => simp
    | cons k ks =>
      have ne := Nat.ne_of_gt (h k (by simp))
      simp [ne]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ, List.cons_append]
    simp only [List.takeWhile_cons, List.dropWhile_cons, beq_self_eq_true, ite_true,
      List.length_cons, ih.1, ih.2, and_self]

theorem scan_offsets (cols : List (List A)) (j offset : Nat) :
    scan j offset cols.length (tags j cols) = offsets offset cols := by
  induction cols generalizing j offset with
  | nil => rfl
  | cons col more ih =>
    have run := split_run j col.length (tags (j+1) more) (tags_ge (j+1) more)
    simp only [List.length_cons, scan, tags, run.1, run.2, offsets, ih]

theorem offset_at (before after : List (List A)) (offset : Nat) :
    (offsets offset (before ++ after))[before.length]? =
      some (offset + before.flatten.length) := by
  induction before generalizing offset with
  | nil => cases after <;> simp [offsets]
  | cons col rest ih =>
    simp [offsets, ih, Nat.add_assoc]

-- A preallocated destination can be filled by index instead of appending.
-- Nothing depends on the unused portion of the buffer.
def put (s : Nat × List A) (x : A) : Nat × List A :=
  (s.1+1, s.2.set s.1 x)

theorem fill_prefix (prior xs buf : List A) (fits : xs.length ≤ buf.length) :
    xs.foldl put (prior.length, prior ++ buf) =
      ((prior ++ xs).length, prior ++ xs ++ buf.drop xs.length) := by
  induction xs generalizing prior buf with
  | nil => simp
  | cons x xs ih =>
    cases buf with
    | nil => simp at fits
    | cons v vs =>
      rw [List.foldl_cons]
      simp only [put, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
      have h : xs.length ≤ vs.length := by simpa using fits
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (prior ++ [x]) vs h

theorem fill_exact (xs buf : List A) (same : xs.length = buf.length) :
    xs.foldl put (0, buf) = (xs.length, xs) := by
  simpa [same] using fill_prefix [] xs buf (Nat.le_of_eq same)

theorem fill_used (xs buf : List A) (fits : xs.length ≤ buf.length) :
    let result := xs.foldl put (0, buf)
    result.2.take result.1 = xs := by
  have h := fill_prefix [] xs buf fits
  simp only [List.length_nil, List.nil_append] at h
  simp [h]

-- Accumulating intact entries and projecting the fields once preserves
-- the order of every coordinate, including repeated observations.
def projectEntry {I J : Type} (s : List I × List J × List A) (e : I × J × A) :=
  (s.1 ++ [e.1], s.2.1 ++ [e.2.1], s.2.2 ++ [e.2.2])

theorem fields_in_order {I J : Type} (entries : List (I × J × A))
    (rows : List I) (cols : List J) (xs : List A) :
    entries.foldl projectEntry (rows, cols, xs) =
      (rows ++ entries.map (·.1), cols ++ entries.map (·.2.1), xs ++ entries.map (·.2.2)) := by
  induction entries generalizing rows cols xs with
  | nil => simp
  | cons e es ih => simp [projectEntry, ih]

end Yulang.BiocExchange
