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

-- A column's placeholder need never be serialized. Conditional on the
-- scalar codecs, block boundaries preserve both presence and cell order.
def emitCell {B : Type} (blank : B) (encode : A → B) : Option A → B
  | none => blank
  | some value => encode value

theorem masked_roundtrip {B : Type} (blank : B) (encode : A → B)
    (decode : B → Option A) (empty : decode blank = none)
    (valid : ∀ x, decode (encode x) = some x) (width : Nat) (xs : List (Option A)) :
    let fields := xs.map (emitCell blank encode)
    (finish (fields.foldl (add width) ([], []))).flatten.map decode = xs := by
  dsimp only
  rw [buffer_order]
  have leftInverse : decode ∘ emitCell blank encode = id := by
    funext x
    cases x <;> simp [emitCell, empty, valid]
  simp [List.map_map, leftInverse]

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

-- A block can also be formed directly from its known input span.
def pieces (width : Nat) : Nat → List A → List (List A)
  | 0, _ => []
  | n+1, xs => xs.take width :: pieces width n (xs.drop width)

theorem pieces_join (width n : Nat) (xs : List A) (enough : xs.length ≤ n*width) :
    (pieces width n xs).flatten = xs := by
  induction n generalizing xs with
  | zero =>
    simp at enough
    simp [pieces, enough]
  | succ n ih =>
    rw [Nat.succ_mul] at enough
    have rest : (xs.drop width).length ≤ n * width := by
      rw [List.length_drop]
      omega
    simp [pieces, ih _ rest]

theorem piece_at (width n i : Nat) (xs : List A) (inside : i < n) :
    (pieces width n xs)[i]? = some ((xs.drop (i*width)).take width) := by
  induction n generalizing i xs with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pieces]
    | succ i =>
      simp [pieces, ih i _ (Nat.lt_of_succ_lt_succ inside), List.drop_drop,
        Nat.succ_mul, Nat.add_comm]

theorem block_count (width len : Nat) (positive : 0 < width) :
    let n := (len+width-1)/width
    len ≤ n*width ∧ (∀ i, i < n → i*width < len) := by
  dsimp only
  have rem := Nat.mod_lt (len+width-1) positive
  have sum := Nat.div_add_mod (len+width-1) width
  rw [Nat.mul_comm width] at sum
  refine ⟨by omega, ?_⟩
  intro i inside
  have bound := Nat.mul_le_mul_right width (Nat.succ_le_iff.mpr inside)
  rw [Nat.succ_mul] at bound
  omega

-- The parser does not trust the file's advertised count for allocation.
-- Runs are newest first. Merging two runs preserves the original order
-- inside them, even when a coordinate occurs many times.
def carry (batch : List A) : List (List A) → List (List A)
  | [] => [batch]
  | older :: tail =>
    if older.length = batch.length then carry (older ++ batch) tail
    else batch :: older :: tail

def unpack (runs : List (List A)) := runs.reverse.flatten

theorem carry_order (runs : List (List A)) (batch : List A) :
    unpack (carry batch runs) = unpack runs ++ batch := by
  induction runs generalizing batch with
  | nil => simp [unpack, carry]
  | cons older tail ih =>
    rw [carry]
    split
    · rw [ih]
      simp [unpack, List.append_assoc]
    · simp [unpack, List.append_assoc]

theorem collected_order (xs : List A) (runs : List (List A)) :
    unpack (xs.foldl (fun rs x => carry [x] rs) runs) = unpack runs ++ xs := by
  induction xs generalizing runs with
  | nil => simp
  | cons x xs ih => simp [ih, carry_order]

theorem unpack_fold (runs : List (List A)) (recent : List A) :
    runs.foldl (fun acc older => older ++ acc) recent = unpack runs ++ recent := by
  induction runs generalizing recent with
  | nil => simp [unpack]
  | cons older tail ih =>
    rw [List.foldl_cons, ih]
    simp [unpack, List.append_assoc]

-- The first component is the history of completed blocks. Only the
-- other two components need to be present while the reader is running.
abbrev Pending (A : Type) := List (List A) × Nat × List (List A)

def expand (s : Pending A) : Buffer A := (s.1, unpack s.2.2)

def push (width : Nat) (s : Pending A) (x : A) : Pending A :=
  let runs := carry [x] s.2.2
  if s.2.1 + 1 = width then (s.1 ++ [unpack runs], 0, [])
  else (s.1, s.2.1 + 1, runs)

theorem pending_blocks (width : Nat) (xs : List A) (s : Pending A)
    (amount : s.2.1 = (expand s).2.length) :
    expand (xs.foldl (push width) s) = xs.foldl (add width) (expand s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have equiv : expand (push width s x) = add width (expand s) x := by
      unfold expand at amount
      simp only [push, add, expand, carry_order, amount, List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add]
      split
      · simp [unpack]
      · simp [carry_order]
    have count : (push width s x).2.1 = (expand (push width s x)).2.length := by
      unfold expand at amount
      simp only [push]
      split
      · simp [expand, unpack]
      · simp [expand, carry_order, amount]
    rw [List.foldl_cons, List.foldl_cons, ih _ count, equiv]

-- The scanner identifies complete byte ranges, including any doubled
-- quote bytes. Decoding reads the range only once it has been validated.
theorem field_range (before body after : List A) :
    ((before ++ body ++ after).drop before.length).take body.length = body := by
  simp [List.append_assoc]

def doubleQuotes (q : Nat) (xs : List Nat) :=
  xs.flatMap fun x => if x = q then [q,q] else [x]

def collapseQuotes (q : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
      if x = q ∧ y = q then q :: collapseQuotes q xs
      else x :: collapseQuotes q (y :: xs)

theorem quoted_field (q : Nat) (xs : List Nat) :
    collapseQuotes q (doubleQuotes q xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = q
    · simp only [doubleQuotes, List.flatMap_cons] at *
      simp [h, collapseQuotes, ih]
    have keep (ys : List Nat) : collapseQuotes q (x :: ys) = x :: collapseQuotes q ys := by
      cases ys <;> simp [collapseQuotes, h]
    simp only [doubleQuotes, List.flatMap_cons] at *
    simp [h, keep, ih]

-- If an input ID maps to its first requested position, later copies
-- can reuse that position after aggregation. Only matching entries
-- need to be kept while the whole stream is being validated.
def atCell (i j : Nat) (e : Nat × Nat × A) : Option A :=
  if e.1 = i ∧ e.2.1 = j then some e.2.2 else none

def project (rows cols : Nat → Option Nat) (e : Nat × Nat × A) :
    Option (Nat × Nat × A) := do
  let i ← rows e.1
  let j ← cols e.2.1
  return (i, j, e.2.2)

theorem selected_cell (rows cols : Nat → Option Nat) (i j r c : Nat)
    (row : ∀ x, rows x = some r ↔ x = i)
    (col : ∀ x, cols x = some c ↔ x = j)
    (xs : List (Nat × Nat × A)) :
    (xs.filterMap (project rows cols)).filterMap (atCell r c) =
      xs.filterMap (atCell i j) := by
  have step (e : Nat × Nat × A) :
      (project rows cols e).bind (atCell r c) = atCell i j e := by
    have ri := row e.1
    have cj := col e.2.1
    cases hr : rows e.1 <;> cases hc : cols e.2.1 <;>
      simp [hr, hc] at ri cj <;>
      simp [project, atCell, hr, hc, ri, cj]
  rw [List.filterMap_filterMap]
  simp [step]

end Yulang.BiocExchange
