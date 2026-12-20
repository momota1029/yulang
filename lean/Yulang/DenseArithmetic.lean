import Std

/-! §4b.2. Runtime dimensions and ordered scalar operations. The scalar
interpretation is a parameter, so no reassociation law is assumed. -/
namespace Yulang.DenseArithmetic
variable {α : Type}

structure Matrix (α : Type) where
  rows : List (List α)
  cols : Nat
  rectangular : ∀ row ∈ rows, row.length = cols

def width (rows : List (List α)) := (rows.headD []).length

def matrix (rows : List (List α)) : Option (Matrix α) :=
  if h : ∀ row ∈ rows, row.length = width rows then some ⟨rows,width rows,h⟩ else none

theorem matrix_iff (rows : List (List α)) :
    (matrix rows).isSome ↔ ∀ row ∈ rows, row.length = width rows := by
  unfold matrix
  split <;> simp_all

def combine (f : α → α → α) (a b : List α) : Option (List α) :=
  if a.length = b.length then some (List.zipWith f a b) else none

theorem combine_iff (f : α → α → α) (a b : List α) :
    (combine f a b).isSome ↔ a.length = b.length := by
  unfold combine
  split <;> simp_all

theorem combine_length (f : α → α → α) (a b c : List α) (h : combine f a b = some c) :
    c.length = a.length := by
  unfold combine at h
  split at h
  · cases h
    simp_all
  · contradiction

structure Scalar (α : Type) where
  zero : α
  add : α → α → α
  mul : α → α → α

def inner (s : Scalar α) (a b : List α) :=
  (List.zipWith s.mul a b).foldl s.add s.zero

def dot (s : Scalar α) (a b : List α) : Option α :=
  (combine s.mul a b).map (fun ps => ps.foldl s.add s.zero)

theorem dot_iff (s : Scalar α) (a b : List α) (v : α) :
    dot s a b = some v ↔ a.length = b.length ∧ inner s a b = v := by
  unfold dot combine inner
  split <;> simp_all

def pointwise (f : α → α → α) (a b : Matrix α) : Option (Matrix α) :=
  if h : a.rows.length = b.rows.length ∧ a.cols = b.cols then
    some ⟨List.zipWith (List.zipWith f) a.rows b.rows, a.cols, by
      intro row hr
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
      rw [List.getElem_zipWith]
      simp only [List.length_zipWith, Nat.lt_min] at hi
      have hx := List.getElem_mem hi.1
      have hy := List.getElem_mem hi.2
      simp [a.rectangular _ hx, b.rectangular _ hy, h.2]⟩
  else none

theorem pointwise_iff (f : α → α → α) (a b : Matrix α) :
    (pointwise f a b).isSome ↔ a.rows.length = b.rows.length ∧ a.cols = b.cols := by
  unfold pointwise
  split <;> simp_all

theorem pointwise_entries (f : α → α → α) (a b c : Matrix α)
    (h : pointwise f a b = some c) :
    c.rows.length = a.rows.length ∧ c.cols = a.cols ∧
      ∀ i : Fin a.rows.length, c.rows[i.val]? =
        (b.rows[i.val]?).bind (fun row => combine f a.rows[i.val] row) := by
  unfold pointwise at h
  split at h
  · next dim =>
    cases h
    refine ⟨by simp [dim.1],rfl,?_⟩
    intro i
    have j : i.val < b.rows.length := by rw [← dim.1]; exact i.isLt
    have k : i.val < (List.zipWith (List.zipWith f) a.rows b.rows).length := by
      rw [List.length_zipWith, Nat.lt_min]
      exact ⟨i.isLt, j⟩
    rw [List.getElem?_eq_getElem k, List.getElem_zipWith, List.getElem?_eq_getElem j]
    simp [combine, a.rectangular _ (List.getElem_mem i.isLt),
      b.rectangular _ (List.getElem_mem j), dim.2]
  · contradiction

def mv (s : Scalar α) (a : Matrix α) (v : List α) : Option (List α) :=
  if a.cols = v.length then some (a.rows.map (fun r => inner s r v)) else none

theorem mv_iff (s : Scalar α) (a : Matrix α) (v w : List α) :
    mv s a v = some w ↔ a.cols = v.length ∧
      w.length = a.rows.length ∧ ∀ i : Fin a.rows.length,
        w[i.val]? = dot s a.rows[i.val] v := by
  unfold mv
  split
  · next h =>
    have eq (i : Fin a.rows.length) : dot s a.rows[i.val] v = some (inner s a.rows[i.val] v) :=
      (dot_iff ..).mpr ⟨(a.rectangular _ (List.getElem_mem i.isLt)).trans h,rfl⟩
    constructor
    · intro e
      cases e
      exact ⟨h, List.length_map _, fun i => by rw [eq i]; simp⟩
    · rintro ⟨_,len,entry⟩
      congr 1
      apply List.ext_getElem?
      intro i
      by_cases hi : i < a.rows.length
      · rw [entry ⟨i,hi⟩, eq]
        simp [List.getElem?_eq_getElem hi]
      · simp [List.getElem?_eq_none (show w.length ≤ i by omega),
          List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  · next h => simp [h]

def column (b : Matrix α) (j : Fin b.cols) :=
  b.rows.attach.map fun r => r.val[j.val]'(by rw [b.rectangular _ r.property]; exact j.isLt)

def mm (s : Scalar α) (a b : Matrix α) : Option (Matrix α) :=
  if a.cols = b.rows.length then
    some ⟨a.rows.map (fun r => List.ofFn fun j => inner s r (column b j)), b.cols, by
      intro row hr
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
      simp⟩
  else none

theorem mm_iff (s : Scalar α) (a b : Matrix α) :
    (mm s a b).isSome ↔ a.cols = b.rows.length := by
  unfold mm
  split <;> simp_all

theorem mm_entries (s : Scalar α) (a b c : Matrix α) (h : mm s a b = some c) :
    c.rows.length = a.rows.length ∧ c.cols = b.cols ∧
    ∀ (i : Fin a.rows.length) (j : Fin b.cols),
      (c.rows[i.val]?.bind (·[j.val]?)) = dot s a.rows[i.val] (column b j) := by
  unfold mm at h
  split at h
  · next dim =>
    cases h
    refine ⟨List.length_map _, rfl, ?_⟩
    intro i j
    rw [show dot s a.rows[i.val] (column b j) = some (inner s a.rows[i.val] (column b j)) from
      (dot_iff ..).mpr ⟨by rw [a.rectangular _ (List.getElem_mem i.isLt), dim]; simp [column], rfl⟩]
    simp
  · contradiction

/-- Broadcast a left coefficient across one row of the right matrix.
Coordinates may be evaluated together. Each still sees the factors
in the order used by inner. -/
def accumulate (s : Scalar α) {n : Nat} (init : Fin n → α)
    (xs : List α) (ys : List (Fin n → α)) : Fin n → α :=
  (xs.zip ys).foldl (fun acc p j => s.add (acc j) (s.mul p.1 (p.2 j))) init

theorem accumulate_entry (s : Scalar α) {n : Nat}
    (xs : List α) (ys : List (Fin n → α)) (init : Fin n → α) (j : Fin n) :
    accumulate s init xs ys j =
      (List.zipWith s.mul xs (ys.map fun r => r j)).foldl s.add (init j) := by
  induction xs generalizing ys init with
  | nil => simp [accumulate]
  | cons x xs ih =>
    cases ys with
    | nil => simp [accumulate]
    | cons y ys =>
      simp only [accumulate, List.zip_cons_cons, List.foldl_cons,
        List.map_cons, List.zipWith_cons_cons]
      exact ih ys (fun k => s.add (init k) (s.mul x (y k)))

def rowsAt (b : Matrix α) : List (Fin b.cols → α) :=
  b.rows.attach.map fun r j => r.val[j.val]'(by rw [b.rectangular _ r.property]; exact j.isLt)

theorem row_product_exact (s : Scalar α) (xs : List α) (b : Matrix α) :
    accumulate s (fun _ => s.zero) xs (rowsAt b) =
      fun j => inner s xs (column b j) := by
  funext j
  rw [accumulate_entry]
  simp [rowsAt, inner, column, List.map_map, Function.comp_def]

end Yulang.DenseArithmetic
