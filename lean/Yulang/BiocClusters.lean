import Std

/-! The kernels below use exact arithmetic. They isolate the algebra of a
weighted graph move, coalescing ordered adjacency entries, and the RMS
approximation. They do not assume an optimal partition or a rounding law. -/
namespace Yulang.BiocClusters

variable {K : Type} [Lean.Grind.CommRing K]

-- A nonzero diagonal represents the entire internal adjacency, including
-- both orientations of internal edges after contraction.
abbrev Arc (K : Type) := Nat × Nat × K

def relabel (group : Nat → Nat) (edge : Arc K) : Arc K :=
  (group edge.1, group edge.2.1, edge.2.2)

def total (f : Nat → Nat → K) : List (Arc K) → K
  | [] => 0
  | (i, j, w) :: es => w * f i j + total f es

-- A CSC reduction may reorder entries and sum equal coordinates.
inductive Coalesce : List (Arc K) → List (Arc K) → Prop where
  | keep (es) : Coalesce es es
  | swap (a b es) : Coalesce (a :: b :: es) (b :: a :: es)
  | add (i j a b es) : Coalesce ((i,j,a) :: (i,j,b) :: es) ((i,j,a+b) :: es)
  | under (e) {es rs} (h : Coalesce es rs) : Coalesce (e :: es) (e :: rs)
  | trans {a b c} (h : Coalesce a b) (g : Coalesce b c) : Coalesce a c

theorem coalesced_total (f : Nat → Nat → K) {es rs : List (Arc K)}
    (h : Coalesce es rs) : total f rs = total f es := by
  induction h with
  | keep => rfl
  | swap a b es => cases a; cases b; simp only [total]; grind
  | add => simp only [total]; grind
  | under e _ ih => cases e; simp only [total, ih]
  | trans _ _ h g => exact g.trans h

-- f can select an ordered pair of groups, an internal edge, or one
-- endpoint's group. This gives the same totals on either level.
theorem contract (group : Nat → Nat) (f : Nat → Nat → K) {es rs : List (Arc K)}
    (h : Coalesce (es.map (relabel group)) rs) :
    total f rs = total (fun i j => f (group i) (group j)) es := by
  rw [coalesced_total f h]
  clear h
  induction es with
  | nil => rfl
  | cons e es ih => rcases e with ⟨i,j,w⟩; simp only [List.map_cons, total, relabel, ih]

def contribution (mass resolution inside volume : K) :=
  mass * inside - resolution * volume * volume

-- Both candidate groups exclude the moving vertex. The self-loop goes
-- with that vertex and cancels. 'mass' is the sum of all column sums.
theorem move_delta (mass r degree loop a b va vb wa wb : K) :
    contribution mass r a va + contribution mass r (b + 2*wb + loop) (vb + degree)
      - (contribution mass r (a + 2*wa + loop) (va + degree) + contribution mass r b vb) =
    2 * ((mass*wb - r*degree*vb) - (mass*wa - r*degree*va)) := by
  unfold contribution
  grind

theorem membership_at {codes : List Nat} (group : Nat → Nat) (i : Nat) (h : i < codes.length) :
    (codes.map group)[i]'(by simpa using h) = group codes[i] := by
  simp

def offsets (center : K) : List K → K
  | [] => 0
  | x :: xs => (x - center) + offsets center xs

def squares (center : K) : List K → K
  | [] => 0
  | x :: xs => (x - center)*(x - center) + squares center xs

attribute [local instance] Lean.Grind.Semiring.natCast

theorem shift (c q : K) (xs : List K) :
    squares q xs = squares c xs + (xs.length : K)*(q-c)*(q-c) - 2*(q-c)*offsets c xs := by
  induction xs with
  | nil => simp [squares, offsets]; grind
  | cons x xs ih =>
    simp only [squares, offsets, List.length_cons, Lean.Grind.Semiring.natCast_succ]
    grind

-- Sum over observations in one coordinate. The formula adds over
-- coordinates and includes the query itself when it belongs to xs.
theorem distance_from_centroid (c q : K) (xs : List K) (centered : offsets c xs = 0) :
    squares q xs = squares c xs + (xs.length : K)*(q-c)*(q-c) := by
  rw [shift c, centered]
  grind

-- Unordered pairs in one reference group split into cross-subgroup
-- pairs and the pairs that stay together in each subgroup.
theorem split_pairs (a b : K) :
    (a+b)*(a+b-1) = a*(a-1) + b*(b-1) + 2*a*b := by
  grind

-- A radius search excludes the query row. Seed the accumulator with
-- its weight and stream each visited row once, even for a zero radius.
def addVote (label : Nat → Nat) (weight : Nat → K) (votes : Nat → K) (i : Nat) :=
  fun j => votes j + if label i = j then weight i else 0

theorem vote_total (label : Nat → Nat) (weight : Nat → K) (j : Nat)
    (rows : List Nat) (votes : Nat → K) :
    (rows.foldl (addVote label weight) votes) j =
      votes j + ((rows.filter fun i => decide (label i = j)).map weight).sum := by
  induction rows generalizing votes with
  | nil => simp; grind
  | cons i rows ih =>
    by_cases h : label i = j <;> simp [ih, addVote, h] <;> grind

-- At a join the two disjoint reference groups have a*b candidate
-- pairs. The products of counts in common columns are the lost pairs.
theorem cross_pairs (a b : Nat) (cells : List (Nat × Nat))
    (counts : a = (cells.map Prod.fst).sum) (counts' : b = (cells.map Prod.snd).sum) :
    (cells.map (fun p => p.1 * p.2)).sum ≤ a * b := by
  subst a b
  induction cells with
  | nil => simp
  | cons p cells ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega

-- A bootstrap draw may repeat a vertex or omit a group. Use the same
-- index for the data and the reference code, without deduplication.
theorem sample_at {α : Type} (data : Nat → α) (code : Nat → Nat)
    (draws : List Nat) (i : Nat) (h : i < draws.length) :
    (draws.map data)[i]'(by simpa using h) = data draws[i] ∧
    (draws.map code)[i]'(by simpa using h) = code draws[i] := by
  simp

def triangle (n : Nat) : Nat := n * (n + 1) / 2

private theorem triangle_succ (n : Nat) : triangle (n+1) = triangle n + n + 1 := by
  have h : (n+1)*(n+1+1) = n*(n+1) + 2*n + 2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  unfold triangle
  rw [h]
  omega

-- Columns of the upper triangle are stored consecutively. Local
-- first-occurrence order can flip a pair relative to the reference.
def packed (a b : Nat) := triangle (max a b) + min a b

theorem packed_swap (a b : Nat) : packed a b = packed b a := by
  simp [packed, Nat.max_comm a b, Nat.min_comm a b]

private theorem triangle_mono {a b : Nat} (h : a ≤ b) : triangle a ≤ triangle b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [triangle_succ]; omega

theorem packed_bound {a b k : Nat} (ha : a < k) (hb : b < k) : packed a b < triangle k := by
  have h := triangle_mono (a := max a b + 1) (b := k) (by omega)
  rw [triangle_succ] at h
  unfold packed
  omega

theorem packed_unique {a b c d : Nat} (h : packed a b = packed c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have same : max a b = max c d := by
    by_cases x : max a b < max c d
    · have y := packed_bound (a := a) (b := b) (k := max c d) (by omega) (by omega)
      rw [h] at y
      unfold packed at y
      omega
    by_cases z : max c d < max a b
    · have y := packed_bound (a := c) (b := d) (k := max a b) (by omega) (by omega)
      rw [← h] at y
      unfold packed at y
      omega
    omega
  unfold packed at h
  rw [same] at h
  omega

-- Consecutive partitions occupy disjoint blocks in the link graph.
-- This is also the strict row order needed for appending CSC columns.
theorem offset_order (p q k i j : Nat) (h : p+k ≤ q) (hi : i < k) :
    p+i < q+j := by omega

def shared (left right : Nat → Nat) (a b : Nat) (rows : List Nat) :=
  rows.filter (fun i => left i == a && right i == b)

theorem mirror_shared (left right : Nat → Nat) (a b : Nat) (rows : List Nat) :
    shared left right a b rows = shared right left b a rows := by
  unfold shared
  simp only [Bool.and_comm]

-- Each input partition has one vote per row. Translating all of its
-- vertex indices by its offset commutes with looking up the row.
theorem vote_at (label : Nat → Int) (offset : Nat) (codes : List Nat)
    (i : Nat) (h : i < codes.length) :
    ((codes.map (offset + ·)).map label)[i]'(by simpa using h) = label (offset + codes[i]) := by
  simp

theorem two_step (label : Nat → Int) (codes : List Nat) (i j : Nat)
    (hi : i < codes.length) (hj : j < codes.length) (same : codes[i] = codes[j]) :
    (codes.map label)[i]'(by simpa using hi) = (codes.map label)[j]'(by simpa using hj) := by
  simp [same]

-- A heatmap reorders a matrix and both ID vectors by the same maps.
-- Reading at the inverse positions recovers the original labelled cell.
def orderedCell (x : Nat → Nat → V) (name : Nat → A) (field : Nat → B)
    (rows cols : Nat → Nat) (i j : Nat) :=
  (name (rows i), field (cols j), x (rows i) (cols j))

theorem original_cell (x : Nat → Nat → V) (name : Nat → A) (field : Nat → B)
    (rows cols p q : Nat → Nat) (hr : Function.RightInverse p rows)
    (hc : Function.RightInverse q cols) (i j : Nat) :
    orderedCell x name field rows cols (p i) (q j) = (name i, field j, x i j) := by
  simp [orderedCell, hr i, hc j]

theorem transpose_cell (x : Nat → Nat → V) (name : Nat → A) (field : Nat → B)
    (rows cols : Nat → Nat) (i j : Nat) :
    orderedCell (fun a b => x b a) field name cols rows j i =
      (field (cols j), name (rows i), x (rows i) (cols j)) := rfl

end Yulang.BiocClusters
