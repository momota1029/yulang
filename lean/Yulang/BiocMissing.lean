import Yulang.BiocSummaries

/-! An explicit mask distinguishes an omitted measurement from the numeric
value zero. The reader is abstract. The list of requested coordinates may
be empty, reordered, or repeated. -/
namespace Yulang.BiocMissing

variable {A B I : Type}

def observed (skip : I → Bool) (read : I → A) : List I → List A
  | [] => []
  | i :: is => if skip i then observed skip read is else read i :: observed skip read is

def fill (skip : I → Bool) (replacement read : I → A) (i : I) :=
  if skip i then replacement i else read i

theorem visible (skip : I → Bool) (read : I → A) (is : List I) :
    observed skip read is = (is.filter (fun i => !(skip i))).map read := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : skip i <;> simp [observed, h, ih]

-- The initial run satisfying the selection needs no index buffer until
-- a gap occurs. Both columns may then use the very same list of indices.
theorem shared_indices (skip : I → Bool) (read : I → A) (front tail : List I)
    (kept : front.any skip = false) :
    observed skip read (front ++ tail) =
      (front ++ tail.filter (fun i => !(skip i))).map read := by
  have same : front.filter (fun i => !(skip i)) = front := by
    apply List.filter_eq_self.mpr
    simpa using kept
  rw [visible, List.filter_append, same]

theorem length_split (skip : I → Bool) (read : I → A) (is : List I) :
    (observed skip read is).length + is.countP skip = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : skip i <;> simp [observed, h] <;> omega

theorem complete (skip : I → Bool) (read : I → A) (is : List I) :
    is.any skip = false ↔ (observed skip read is).length = is.length := by
  have lengths := length_split skip read is
  have hit := BiocSummaries.any_hit skip is
  constructor
  · intro h
    have hn : ¬0 < is.countP skip := by
      intro pos
      have ht := hit.mpr pos
      simp [h] at ht
    omega
  · intro h
    cases ht : is.any skip with
    | false => rfl
    | true =>
      have pos := hit.mp ht
      omega

-- Agreeing on the selected, unmasked part suffices for all pure reducers.
theorem ignored (skip : I → Bool) (f g : I → A) (is : List I)
    (agree : ∀ i ∈ is, skip i = false → f i = g i) :
    observed skip f is = observed skip g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have rest := ih (fun j mem => agree j (List.mem_cons_of_mem i mem))
    cases h : skip i with
    | true => simp [observed, h, rest]
    | false => simp [observed, h, rest, agree i (by simp) h]

theorem observed_fill (skip : I → Bool) (replacement read : I → A) (is : List I) :
    observed skip (fill skip replacement read) is = observed skip read is := by
  apply ignored
  intro i _ h
  simp [fill, h]

theorem fill_at (skip : I → Bool) (replacement read : I → A) (i : I) (h : skip i = true) :
    fill skip replacement read i = replacement i := by simp [fill, h]

theorem fold_observed (step : B → A → B) (skip : I → Bool) (read : I → A)
    (is : List I) (s : B) :
    (observed skip read is).foldl step s =
      is.foldl (fun b i => if skip i then b else step b (read i)) s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => cases h : skip i <;> simp [observed, h, ih]

theorem selected {J : Type} (index : J → I) (skip : I → Bool) (read : I → A) (js : List J) :
    observed (skip ∘ index) (read ∘ index) js = observed skip read (js.map index) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [observed, ih]

abbrev Cell := Nat × Nat

def marked (cells : List Cell) (i : Cell) : Bool := decide (i ∈ cells)

theorem transposed (cells : List Cell) (i j : Nat) :
    marked (cells.map Prod.swap) (j,i) = marked cells (i,j) := by
  have h : ((j,i) ∈ cells.map Prod.swap) ↔ (i,j) ∈ cells := by
    constructor
    · intro mem
      obtain ⟨⟨x,y⟩, old, eq⟩ := List.mem_map.mp mem
      cases eq
      exact old
    · exact fun mem => List.mem_map.mpr ⟨(i,j), mem, rfl⟩
  simp [marked, h]

theorem duplicate (cells : List Cell) (i j : Cell) :
    marked (i :: i :: cells) j = marked (i :: cells) j := by
  by_cases h : j = i <;> simp [marked, h]

theorem union (a b : List Cell) (i : Cell) :
    marked (a ++ b) i = (marked a i || marked b i) := by simp [marked]

-- Deleting a position must delete its weight, without shifting the
-- weights of later observations onto earlier ones.
theorem paired (skip : I → Bool) (weight : I → A) (read : I → B) (is : List I) :
    (observed skip weight is).zip (observed skip read is) =
      observed skip (fun i => (weight i, read i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : skip i <;> simp [observed, h, ih]

-- Full-axis totals are prepared once. Subtract just the missing
-- positions, including missing positions with no stored numerical entry.
theorem remaining (is : List I) (skip : I → Bool) (w : I → Int) :
    (is.map w).sum - ((is.filter skip).map w).sum = (observed skip w is).sum ∧
    (is.map (fun i => w i * w i)).sum -
      ((is.filter skip).map (fun i => w i * w i)).sum =
      (observed skip (fun i => w i * w i) is).sum := by
  rw [visible, visible]
  exact ⟨BiocSummaries.missing_mass is w skip, BiocSummaries.missing_mass is _ skip⟩

-- At a boundary of a compressed run, ignore absent measurements and
-- the explicitly listed exceptions to the baseline, in the same order.
def firstBaseline : List Nat → List Nat → List Nat → Option Nat
  | [], _, _ => none
  | i :: is, xs, hs =>
    if xs.head? = some i then firstBaseline is xs.tail hs
    else if hs.head? = some i then firstBaseline is xs hs.tail
    else some i

private theorem different_head (p : Nat → Bool) (is : List Nat) (i : Nat)
    (fresh : i ∉ is) : is.find? p ≠ some i := by
  exact fun h => fresh (List.mem_of_find?_eq_some h)

theorem baseline (exception hole : Nat → Bool) (is : List Nat)
    (unique : is.Nodup) (apart : ∀ i ∈ is, exception i = true → hole i = false) :
    firstBaseline is (is.filter exception) (is.filter hole) =
      is.find? (fun i => !(exception i || hole i)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    have rest := ih nodup (fun j h => apart j (List.mem_cons_of_mem i h))
    have ne := different_head exception is i fresh
    have nh := different_head hole is i fresh
    cases ex : exception i with
    | true =>
      have h := apart i (by simp) ex
      simp [ex, h, firstBaseline, rest]
    | false =>
      cases h : hole i <;> simp [ex, h, firstBaseline, ne, nh, rest]

theorem last_baseline (exception hole : Nat → Bool) (is : List Nat)
    (unique : is.Nodup) (apart : ∀ i ∈ is, exception i = true → hole i = false) :
    firstBaseline is.reverse (is.filter exception).reverse (is.filter hole).reverse =
      is.reverse.find? (fun i => !(exception i || hole i)) := by
  rw [← List.filter_reverse, ← List.filter_reverse]
  exact baseline _ _ _ ((List.reverse_perm is).symm.nodup unique) (fun i h => apart i (List.mem_reverse.mp h))

-- Presence belongs to the axis, independently of a numeric estimate
-- (in particular, a legitimate zero and a missing result differ).
theorem enough_observations (skip : I → Bool) (read : I → A) (is : List I) (need : Nat) :
    need ≤ (observed skip read is).length ↔ need + is.countP skip ≤ is.length := by
  have := length_split skip read is
  omega

-- Apply this identity after mask removal. A compressed run contributes
-- to the target count exactly when its implicit value is a hit.
theorem implicit_count (stored hit : A → Bool) (baseline : Bool) (xs : List A)
    (same : ∀ x, stored x = false → hit x = baseline) :
    xs.countP hit = (xs.filter stored).countP hit +
      (if baseline then xs.length - (xs.filter stored).length else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le := List.length_filter_le stored xs
    cases h : stored x with
    | true => cases v : hit x <;> simp [h, v] <;> omega
    | false =>
      have v := same x h
      cases baseline <;> simp [h, v] at * <;> omega

-- Twice a midrank is the sum of the first and last one-based ranks.
-- An inserted block shifts exactly the ranks above it.
theorem zero_block_ranks (below zeros before width : Nat) :
    (below + 1) + (below + zeros) = 2 * below + zeros + 1 ∧
    ((before + zeros) + 1) + (before + zeros + width) =
      (before + 1) + (before + width) + 2 * zeros := by omega

end Yulang.BiocMissing
