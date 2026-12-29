import Yulang.NestedColumns

/-!
Sparse columns, implicit zeroes and the small triangular state used by
block PCA. Only the indexing identities and the exact algebra of the
reduction are modeled here. The numerical implementation uses binary64.
-/
namespace Yulang.BiocSparse

open NestedColumns

variable {A : Type}

-- A CSC scan keeps one accumulator for each row. The step can
-- include rounding, compensation and the column number. Projecting
-- after the scan must preserve the *order* of the retained terms.
def updateRow {S : Type} (step : S → A → S) (s : Nat → S)
    (e : Nat × A) (row : Nat) : S :=
  if e.1 = row then step (s row) e.2 else s row

theorem rowOrder {S : Type} (step : S → A → S) (es : List (Nat × A))
    (s : Nat → S) (row : Nat) :
    es.foldl (updateRow step) s row =
      (es.filter (fun e => decide (e.1 = row))).foldl (fun a e => step a e.2) (s row) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    by_cases h : e.1 = row <;> simp [h, updateRow]

-- A column cursor starts at the first possible match. With distinct
-- ordered rows it can skip at most one entry on a one-row advance.
def advance (i : Nat) : List (Nat × A) → List (Nat × A)
  | [] => []
  | e :: es => if e.1 = i then es else e :: es

theorem cursorStep (i : Nat) (es : List (Nat × A))
    (sorted : es.Pairwise (fun a b => a.1 < b.1))
    (start : ∀ e ∈ es, i ≤ e.1) :
    advance i es = es.filter (fun e => decide (i < e.1)) := by
  cases es with
  | nil => rfl
  | cons e es =>
    have first := start e (by simp)
    have after := (List.pairwise_cons.mp sorted).1
    have keep : es.filter (fun x => decide (i < x.1)) = es := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (Nat.lt_of_le_of_lt first (after x hx))
    by_cases h : e.1 = i
    · simp [advance, h, keep]
    · have lt : i < e.1 := by omega
      simp [advance, h, lt, keep]

def pointer (columns : List (List A)) (j : Nat) :=
  ((columns.take j).map List.length).sum

theorem endpoints (columns : List (List A)) :
    pointer columns 0 = 0 ∧ pointer columns columns.length = columns.flatten.length := by
  simp [pointer]

theorem slice (xs : List (List A)) (col : List A) (ys : List (List A)) :
    let cols := xs ++ [col] ++ ys
    let start := pointer cols xs.length
    let stop := pointer cols (xs.length + 1)
    start ≤ stop ∧ window start (stop-start) cols.flatten = col := by
  dsimp only [pointer]
  have h : (xs ++ [col]).length = xs.length + 1 := by simp
  rw [← h, List.take_left, List.append_assoc, List.take_left]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.le_add_right, Nat.add_sub_cancel_left, true_and]
  rw [← List.append_assoc, List.flatten_append, List.flatten_append]
  simpa [sizes] using middle xs.flatten col ys.flatten

variable {K : Type} [Lean.Grind.CommRing K]

-- A coordinate contributes to one row. These identities are independent
-- of how many other entries precede or follow it.
def scatter (i : Nat) (x : Nat → K) : List (Nat × Nat × K) → K
  | [] => 0
  | (r,c,v) :: es => (if r = i then v*x c else 0) + scatter i x es

theorem drop_zero (i r c : Nat) (x : Nat → K) (es : List (Nat × Nat × K)) :
    scatter i x ((r,c,0)::es) = scatter i x es := by
  rw [scatter]
  split <;> grind

theorem combine (i r c : Nat) (v w : K) (x : Nat → K) (es : List (Nat × Nat × K)) :
    scatter i x ((r,c,v)::(r,c,w)::es) = scatter i x ((r,c,v+w)::es) := by
  simp only [scatter]
  split <;> grind

theorem reorder (i : Nat) (x : Nat → K) (a b : List (Nat × Nat × K)) (h : a.Perm b) :
    scatter i x a = scatter i x b := by
  induction h with
  | nil => rfl
  | cons e _ ih => cases e; simp [scatter, ih]
  | swap u v es => cases u; cases v; simp only [scatter]; grind
  | trans _ _ ab bc => exact ab.trans bc

theorem zero_offsets (n : Nat) (m : Rat) :
    ((List.replicate n (0 : Rat)).map (fun v => (v-m)*(v-m))).foldl (· + ·) 0 =
      (n : Rat) * (m*m) := by
  suffices ∀ z : Rat, ((List.replicate n (0 : Rat)).map (fun v => (v-m)*(v-m))).foldl (· + ·) z =
      z + (n : Rat) * (m*m) by
    rw [this]
    grind
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    intro z
    rw [List.replicate_succ, List.map_cons, List.foldl_cons, ih]
    grind

-- Orthogonal row operations preserve each entry of the cross product.
-- No explicit cross product needs to be formed by the implementation.
theorem rotate (c s a b x y : K) (unit : c*c + s*s = 1) :
    (c*a+s*b)*(c*x+s*y) + (c*b-s*a)*(c*y-s*x) = a*x+b*y := by
  grind

-- A finite table of rows is observed one pair of coordinates at a
-- time. The block theorem only assumes that each update is built from
-- permutations, unit rotations and removal of an actual zero row.
def gram (i j : Nat) : List (Nat → K) → K
  | [] => 0
  | r :: rs => r i * r j + gram i j rs

theorem gram_append (i j : Nat) (a b : List (Nat → K)) :
    gram i j (a ++ b) = gram i j a + gram i j b := by
  induction a with
  | nil => simp [gram]; grind
  | cons r rs ih => simp only [List.cons_append, gram, ih]; grind

-- Once centered, each originally empty row has the same value, which
-- need not be zero. Replacing all these rows by one weighted row
-- preserves each entry of the cross product, including off-diagonals.
theorem gram_permutation (i j : Nat) {a b : List (Nat → K)} (h : a.Perm b) :
    gram i j a = gram i j b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [gram, ih]
  | swap u v es => simp only [gram]; grind
  | trans _ _ ab bc => exact ab.trans bc

attribute [local instance] Lean.Grind.Semiring.natCast

theorem gram_repeat (i j n : Nat) (row : Nat → K) :
    gram i j (List.replicate n row) = (n : K) * row i * row j := by
  induction n with
  | zero => simp only [List.replicate_zero, gram]; grind
  | succ n ih => rw [List.replicate_succ, gram, ih, Lean.Grind.Semiring.natCast_succ]; grind

theorem gram_collapse (i j n : Nat) (row : Nat → K) (w : K)
    (whole kept : List (Nat → K)) (split : whole.Perm (kept ++ List.replicate n row))
    (weight : w * w = (n : K)) :
    gram i j whole = gram i j (kept ++ [fun k => w * row k]) := by
  rw [gram_permutation i j split, gram_append, gram_repeat, gram_append]
  simp only [gram]
  grind

-- A repeated coordinate is recovered by dividing its one compact
-- coefficient by w. This is the inner-product part of that expansion.
theorem expand_repeat (n : Nat) (a b u v w : K)
    (weight : w*w = (n : K)) (left : w*u = a) (right : w*v = b) :
    (n : K)*u*v = a*b := by grind

inductive Reduce : List (Nat → K) → List (Nat → K) → Prop where
  | keep (rows) : Reduce rows rows
  | swap (a b rows) : Reduce (a :: b :: rows) (b :: a :: rows)
  | zero (rows) : Reduce ((fun _ => 0) :: rows) rows
  | plane (a b : Nat → K) (rows) (c s : K) (unit : c*c + s*s = 1) :
      Reduce (a :: b :: rows)
        ((fun i => c*a i + s*b i) :: (fun i => c*b i - s*a i) :: rows)
  | under (r) {a b} (h : Reduce a b) : Reduce (r :: a) (r :: b)
  | trans {a b c} (h : Reduce a b) (g : Reduce b c) : Reduce a c

theorem gram_reduce (i j : Nat) {a b : List (Nat → K)} (h : Reduce a b) :
    gram i j b = gram i j a := by
  induction h with
  | keep => rfl
  | swap => simp only [gram]; grind
  | zero => simp only [gram]; grind
  | plane a b _ c s unit =>
    have := rotate c s (a i) (b i) (a j) (b j) unit
    simp only [gram]
    grind
  | under _ _ ih => simp only [gram, ih]
  | trans _ _ ih jh => exact jh.trans ih

theorem gram_blocks (i j : Nat)
    (step : List (Nat → K) → List (Nat → K) → List (Nat → K))
    (preserve : ∀ r block, Reduce (r ++ block) (step r block))
    (initial : List (Nat → K)) (blocks : List (List (Nat → K))) :
    gram i j (blocks.foldl step initial) = gram i j (initial ++ blocks.flatten) := by
  induction blocks generalizing initial with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, gram_append, gram_reduce i j (preserve initial b),
      List.flatten_cons, ← List.append_assoc, gram_append i j (initial ++ b)]

theorem projection (x base delta scale weight m : K)
    (h : x - base - delta = scale * m) :
    (x - (base + delta))*weight = scale * (m*weight) := by grind

-- The transformed value of an absent entry is b. In a column product
-- the same b occurs in every term. In a row product it may vary by term.
def specified : List (K × K × Option K) → K
  | [] => 0
  | (w,b,x) :: xs => w * x.getD b + specified xs

def baseline : List (K × K × Option K) → K
  | [] => 0
  | (w,b,_) :: xs => w*b + baseline xs

def correction : List (K × K × Option K) → K
  | [] => 0
  | (_,_,none) :: xs => correction xs
  | (w,b,some x) :: xs => w*x - w*b + correction xs

theorem affine_dot (xs : List (K × K × Option K)) :
    specified xs = baseline xs + correction xs := by
  induction xs with
  | nil => simp only [specified, baseline, correction]; grind
  | cons x xs ih =>
    obtain ⟨w,b,x⟩ := x
    cases x <;> simp only [specified, Option.getD, baseline, correction, ih] <;> grind

-- A transpose product can share the sum of weights across columns.
theorem repeated_baseline (b : K) (xs : List (K × Option K)) :
    baseline (xs.map (fun x => (x.1,b,x.2))) = (xs.map Prod.fst).sum * b := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, baseline]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, baseline, ih]
    grind

-- Score of a linear combination of right directions. Matrix entries
-- and basis vectors are functions of the same finite set of indices.
def action (x v : Nat → K) : List Nat → K
  | [] => 0
  | j :: js => x j * v j + action x v js

def blend : List (K × (Nat → K)) → Nat → K
  | [] => fun _ => 0
  | (w,v) :: ws => fun i => w*v i + blend ws i

theorem action_add (js : List Nat) (x u v : Nat → K) (w : K) :
    action x (fun i => w*u i + v i) js = w*action x u js + action x v js := by
  induction js with
  | nil => simp only [action]; grind
  | cons j js ih => simp only [action, ih]; grind

theorem sketch_scores (js : List Nat) (x : Nat → K) (ws : List (K × (Nat → K))) :
    action x (blend ws) js = (ws.map fun a => a.1 * action x a.2 js).sum := by
  induction ws with
  | nil =>
    induction js with
    | nil => rfl
    | cons j js ih => simp only [action, blend, List.map_nil, List.sum_nil] at *; grind
  | cons pair ws ih =>
    obtain ⟨w,v⟩ := pair
    rw [blend, action_add, ih, List.map_cons, List.sum_cons]

-- Treat each pair as (fitted contribution, residual). Unexplained
-- energy is still part of the denominator of a truncated PCA.
theorem orthogonal_energy (xs : List (Nat → K)) (f r : Nat)
    (h : gram f r xs = 0) :
    (xs.map (fun x => (x f + x r) * (x f + x r))).sum = gram f f xs + gram r r xs := by
  suffices ext : (xs.map (fun x => (x f + x r) * (x f + x r))).sum =
      gram f f xs + gram r r xs + (1+1)*gram f r xs by
    rw [ext, h]
    grind
  clear h
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, gram]; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, gram, ih]; grind

-- An already validated physical line contributes zero entries
-- (header or comment), one entry, or the entry followed by its mirror.
def entries : Option (A × Option A) → List A
  | none => []
  | some (e,none) => [e]
  | some (e,some mirror) => [e,mirror]

def consume {S : Type} (step : S → A → S) (s : S) : Option (A × Option A) → S
  | none => s
  | some (e,none) => step s e
  | some (e,some mirror) => step (step s e) mirror

theorem expanded_fold {S : Type} (step : S → A → S) (init : S)
    (lines : List (Option (A × Option A))) :
    lines.foldl (consume step) init = (lines.flatMap entries).foldl step init := by
  induction lines generalizing init with
  | nil => rfl
  | cons a lines ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
    cases a with
    | none => rfl
    | some pair =>
      obtain ⟨x,tail⟩ := pair
      cases tail <;> rfl

-- Scale the three terms together when a finite quotient would be
-- hidden by overflow in an intermediate sum or difference.
theorem scaled_difference (x a b m s y : K) (h : x - a - b = s * y) :
    m*x - m*a - m*b = s * (m*y) := by grind

theorem scaled_restore (a b s y m : K) :
    m*(a + (b + s*y)) = m*a + (m*b + (m*s)*y) := by grind

theorem scaled_energy (xs : List K) (m : K) :
    (xs.map (fun x => (m*x)*(m*x))).sum = m*m*(xs.map (fun x => x*x)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

end Yulang.BiocSparse
