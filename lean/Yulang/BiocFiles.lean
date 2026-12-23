import Yulang.BiocSparse

/-!
Streaming numeric rows. Input decoding, errors, rounding and the
realization of the algebra by the script engine are not modeled.
-/
namespace Yulang.BiocFiles

open BiocSparse

variable {A B : Type}

-- Each completed batch or final short batch consumes the same prefix.
-- At every point the parameter i denotes the first original row of
-- the next block, even if its width differs from its predecessors.
def scan (step : B → Nat → A → B) : B × Nat → A → B × Nat
  | (z,i), x => (step z i x, i+1)

theorem next_index (step : B → Nat → A → B) (xs : List A) (z : B) (i : Nat) :
    (xs.foldl (scan step) (z,i)).2 = i + xs.length := by
  induction xs generalizing z i with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, scan, ih, List.length_cons]
    omega

theorem indexed_blocks (step : B → Nat → A → B) (parts : List (List A)) (z : B) (i : Nat) :
    parts.foldl (fun s xs => ((xs.foldl (scan step) s).1, s.2 + xs.length)) (z,i) =
      parts.flatten.foldl (scan step) (z,i) := by
  induction parts generalizing z i with
  | nil => rfl
  | cons xs parts ih =>
    rw [List.foldl_cons, ← next_index step xs z i,
      List.flatten_cons, List.foldl_append]
    cases h : xs.foldl (scan step) (z,i)
    exact ih _ _

variable {K : Type} [Lean.Grind.CommRing K]

-- Column 0 is the intercept. The first row of an upper triangular
-- reduction carries the means multiplied by its leading coefficient.
def subtract (c x : Nat → K) (j : Nat) : K := x j - x 0 * c j

theorem centered_gram (xs : List (Nat → K)) (i j : Nat) (c : Nat → K) :
    gram i j (xs.map (subtract c)) =
      gram i j xs - c i * gram 0 j xs - c j * gram i 0 xs + c i * c j * gram 0 0 xs := by
  induction xs with
  | nil => simp only [List.map_nil, gram]; grind
  | cons x xs ih => simp only [List.map_cons, gram, ih, subtract]; grind

theorem zero_first (xs : List (Nat → K)) (i : Nat) (h : ∀ x ∈ xs, x 0 = 0) :
    gram 0 i xs = 0 ∧ gram i 0 xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨left,right⟩ := ih hs
    simp only [gram, hx, left, right]
    grind

theorem intercept_mean (xs tail : List (Nat → K)) (top : Nat → K) (i : Nat) (a : K)
    (iso : ∀ i j, gram i j xs = gram i j (top :: tail))
    (zeros : ∀ x ∈ tail, x 0 = 0) (h : top i = top 0 * a) :
    gram 0 i xs = gram 0 0 xs * a := by
  rw [iso, iso 0 0, gram, gram, (zero_first tail i zeros).1, (zero_first tail 0 zeros).1]
  grind

theorem remove_intercept (xs tail : List (Nat → K)) (top : Nat → K) (i j : Nat) (c : Nat → K)
    (iso : ∀ i j, gram i j xs = gram i j (top :: tail))
    (zeros : ∀ x ∈ tail, x 0 = 0)
    (hi : top i = top 0 * c i) :
    gram i j (xs.map (subtract c)) = gram i j tail := by
  rw [centered_gram, iso i j, iso 0 j, iso i 0, iso 0 0]
  simp only [gram, (zero_first tail i zeros).2, (zero_first tail j zeros).1,
    (zero_first tail 0 zeros).1]
  grind

theorem scale_columns (xs : List (Nat → K)) (i j : Nat) (f : Nat → K) :
    gram i j (xs.map fun x k => x k * f k) = gram i j xs * f i * f j := by
  induction xs with
  | nil => simp only [List.map_nil, gram]; grind
  | cons x xs ih => simp only [List.map_cons, gram, ih]; grind

-- When the file has fewer rows than columns, reduce its transpose.
-- Each row of the transpose holds the centered, rescaled values of
-- one input column, in sample order. The identity also covers a
-- zero unit without requiring division in the model.
theorem wide_column (xs : List K) (raw : K → K) (origin unit offset factor divisor : K)
    (value : ∀ x ∈ xs, x - origin = unit * raw x) (scale : factor * divisor = unit) :
    (((xs.map raw).map (fun x => x - offset)).map (fun x => x * factor)).map
        (fun x => x * divisor) =
      xs.map (fun x => (x - origin) - unit * offset) := by
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x hx
  have h := value x hx
  grind

-- The temporary table supplies exactly the rows at the chosen positions.
-- All ordering and filtering has already been decided by selected.
theorem selected_read (selected : List Nat) (read original : Nat → A) (f : Nat → A → B)
    (h : ∀ i ∈ selected, read i = original i) :
    selected.map (fun i => f i (read i)) = selected.map (fun i => f i (original i)) := by
  apply List.map_congr_left
  intro i hi
  rw [h i hi]

-- D has feature rows and sample columns. Applying Dᵀ D to a vector
-- can be evaluated one feature at a time, with no explicit transpose.
theorem gram_action (rows : List (Nat → K)) (ids : List Nat) (v : Nat → K) (i : Nat) :
    action (fun j => gram i j rows) v ids =
      (rows.map fun r => r i * action r v ids).sum := by
  induction rows with
  | nil =>
    induction ids with
    | nil => rfl
    | cons j js ih => simp only [action, gram, List.map_nil, List.sum_nil] at *; grind
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction ids with
    | nil => simp only [action]; grind
    | cons j js ih => simp only [action, gram] at ih ⊢; grind

-- From D v = d u and the eigenvector equation, the scores Dᵀ u
-- equal d v. Cancellation is only required for a non-null component.
theorem dual_scores (rows : List (Nat → K)) (ids : List Nat) (v : Nat → K)
    (u : (Nat → K) → K) (i : Nat) (d : K)
    (cancel : ∀ a b, d*a = d*b → a = b)
    (project : ∀ r ∈ rows, action r v ids = d * u r)
    (eig : action (fun j => gram i j rows) v ids = d * (d * v i)) :
    (rows.map fun r => r i * u r).sum = d * v i := by
  apply cancel
  rw [← eig, gram_action]
  clear eig
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons r rs ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp project
    simp only [List.map_cons, List.sum_cons, h]
    have := ih tail
    grind

-- Consumer of a projected sample, in the fitted feature order.
theorem score_fold (xs : List Nat) (x w : Nat → K) (a : K) :
    xs.foldl (fun z j => z + x j * w j) a = a + action x w xs := by
  induction xs generalizing a with
  | nil => simp only [List.foldl_nil, action]; grind
  | cons j js ih => rw [List.foldl_cons, ih, action]; grind

-- A pass over stored feature rows can accumulate all samples or
-- contract each feature against the same sample vector.
theorem action_swap (is : List Nat) (x v : Nat → K) :
    action x v is = action v x is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [action, action, ih]; grind

theorem transpose_pairing (is js : List Nat) (x : Nat → Nat → K) (u v : Nat → K) :
    action (fun i => action (x i) v js) u is =
      action (fun j => action (fun i => x i j) u is) v js := by
  induction is with
  | nil =>
    induction js with
    | nil => rfl
    | cons j js ih => simp only [action] at *; grind
  | cons i is ih =>
    rw [action, ih, action_swap js _ v, action_swap js _ v]
    simp only [action]
    have h := action_add js v (x i) (fun j => action (fun i => x i j) u is) (u i)
    have eq : (fun j => x i j * u i + action (fun i => x i j) u is) =
              (fun j => u i * x i j + action (fun i => x i j) u is) := by
      funext j
      grind
    rw [eq, action_swap js _ v, h]
    grind

-- The denominator for a truncated PCA includes every feature and
-- sample, independently of the side visited in the outer loop.
theorem total_by_axis (is js : List Nat) (x : Nat → Nat → K) :
    (is.map fun i => action (x i) (x i) js).sum =
      (js.map fun j => action (fun i => x i j) (fun i => x i j) is).sum := by
  induction is with
  | nil =>
    induction js with
    | nil => rfl
    | cons j js ih => simp only [List.map_cons, List.sum_cons, action] at *; grind
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction js with
    | nil => simp only [action, List.map_nil, List.sum_nil]; grind
    | cons j js ih => simp only [List.map_cons, List.sum_cons, action] at ih ⊢; grind

-- Model factor codes in first-seen order. String hashing and collision
-- resolution are separate from the contract of the encoder.
def encodeNames (levels : List String) : List String → List (String × Nat)
  | [] => []
  | x :: xs =>
    let i := levels.idxOf x
    (x,i) :: encodeNames (if i < levels.length then levels else levels ++ [x]) xs

-- true marks an empty header, false marks a repeated one.
def firstBadName (seen : List String) : List String → Option (Nat × Bool)
  | [] => none
  | x :: xs =>
    if x = "" then some (seen.length,true)
    else if x ∈ seen then some (seen.length,false)
    else firstBadName (seen ++ [x]) xs

def firstBadCode (i : Nat) : List (String × Nat) → Option (Nat × Bool)
  | [] => none
  | (x,c) :: xs =>
    if x = "" then some (i,true)
    else if c < i then some (i,false)
    else firstBadCode (i+1) xs

theorem first_bad_header (seen names : List String) :
    firstBadCode seen.length (encodeNames seen names) = firstBadName seen names := by
  induction names generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    by_cases empty : x = ""
    · simp only [encodeNames, firstBadCode, firstBadName, empty, ite_true]
    by_cases used : x ∈ seen
    · simp [encodeNames, firstBadCode, firstBadName, empty, List.idxOf_lt_length_iff, used]
    · simpa [encodeNames, firstBadCode, firstBadName, empty, List.idxOf_lt_length_iff, used]
        using ih (seen ++ [x])

-- A code equal to the number of known levels denotes the first
-- occurrence of a new key. No later occurrence changes the prefix.
def extendLevels (seen : List String) (e : String × Nat) :=
  if e.2 = seen.length then seen ++ [e.1] else seen

theorem level_codes (seen names : List String) :
    (encodeNames seen names).foldl extendLevels seen =
      names.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) seen := by
  induction names generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    by_cases used : x ∈ seen
    · have earlier := List.idxOf_lt_length_of_mem used
      simp [encodeNames, extendLevels, earlier, Nat.ne_of_lt earlier, used, ih]
    · simp [encodeNames, extendLevels, List.idxOf_eq_length used, used, ih]

theorem level_capacity (seen names : List String) :
    let entries := encodeNames seen names
    entries.length = names.length ∧
      (entries.foldl extendLevels seen).length ≤ seen.length + names.length := by
  dsimp only
  rw [level_codes]
  constructor
  · induction names generalizing seen <;> simp_all [encodeNames]
  · induction names generalizing seen with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons]
      by_cases used : x ∈ seen
      · rw [ite_eq_left used]
        have := ih seen
        omega
      · rw [ite_eq_right used]
        have := ih (seen ++ [x])
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega

-- Every feature writes the same number of equally wide pieces.
-- The local piece number is converted to a row of the temporary table.
theorem tile_position (before : List (List A)) (xs : List A) (after : List (List A))
    (blocks b : Nat) (same : ∀ r ∈ before, r.length = blocks) (h : b < xs.length) :
    (before ++ xs :: after).flatten[before.length * blocks + b]? = xs[b]? := by
  have width : before.flatten.length = before.length * blocks := by
    induction before with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨hr,tail⟩ := List.forall_mem_cons.mp same
      simp [hr, ih tail, Nat.succ_mul, Nat.add_comm]
  rw [List.flatten_append, List.getElem?_append_right (by omega), width]
  simp only [Nat.add_sub_cancel_left, List.flatten_cons, List.getElem?_append_left h]

-- Padding is removed before normalization and before QR. Mapping over
-- those fragments and concatenating gives the original sample order.
theorem tile_values (parts : List (List A)) (padding : List A → List A) (f : A → B) :
    (parts.map (fun p => ((p ++ padding p).take p.length).map f)).flatten =
      parts.flatten.map f := by
  simp [List.map_flatten]

end Yulang.BiocFiles
