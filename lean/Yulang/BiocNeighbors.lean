import Std

/-! Exact searches retain a bounded set per query. Keys include the
reference row to distinguish equal distances. The order is abstract; the
floating point metric and the array heap representation are separate. -/
namespace Yulang.BiocNeighbors

variable {A : Type} {precedes : A → A → Prop} {k : Nat}

def Best (precedes : A → A → Prop) (k : Nat) (kept discarded : List A) : Prop :=
  kept.length = k ∧ ∀ a ∈ kept, ∀ b ∈ discarded, precedes a b

theorem start (keys : List A) : Best precedes keys.length keys [] := by
  simp [Best]

theorem ignore_worse
    (chain : ∀ {a b c}, precedes a b → precedes b c → precedes a c)
    {kept discarded : List A} {worst incoming : A}
    (best : Best precedes k kept discarded)
    (bound : ∀ a ∈ kept, precedes a worst)
    (later : precedes worst incoming) :
    Best precedes k kept (incoming :: discarded) := by
  refine ⟨best.1, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact chain (bound a ha) later
  · exact best.2 a ha b h

theorem replace_worst
    (chain : ∀ {a b c}, precedes a b → precedes b c → precedes a c)
    {rest discarded : List A} {worst incoming : A}
    (best : Best precedes k (worst :: rest) discarded)
    (bound : ∀ a ∈ rest, precedes a worst)
    (earlier : precedes incoming worst) :
    Best precedes k (incoming :: rest) (worst :: discarded) := by
  refine ⟨by simpa using best.1, ?_⟩
  intro a ha b hb
  have le : precedes a worst := by
    rcases List.mem_cons.mp ha with rfl | h
    · exact earlier
    · exact bound a h
  rcases List.mem_cons.mp hb with rfl | h
  · exact le
  · exact chain le (best.2 worst (by simp) b h)

theorem reorder {kept sorted discarded : List A}
    (best : Best precedes k kept discarded) (perm : kept.Perm sorted) :
    Best precedes k sorted discarded := by
  exact ⟨perm.length_eq.symm.trans best.1,
    fun a ha => best.2 a (perm.mem_iff.mpr ha)⟩

-- Split planes give a lower bound on the opposite side. This instance
-- uses integral coordinates. Floating point evaluation is not modeled.
theorem split_bound (q plane x : Int)
    (opposite : (q ≤ plane ∧ plane ≤ x) ∨ (x ≤ plane ∧ plane ≤ q)) :
    (q - plane).natAbs ≤ (q - x).natAbs := by
  omega

-- Once the heap is full only a *strictly* larger bound lets us skip
-- a whole subtree. Equal distances could still improve the row ID.
theorem prune_subtree (distance : A → Nat) (limit gap : Nat)
    {kept discarded subtree : List A}
    (earlier : ∀ a b, distance a < distance b → precedes a b)
    (best : Best precedes k kept discarded)
    (full : ∀ a ∈ kept, distance a ≤ limit)
    (lower : ∀ a ∈ subtree, gap ≤ distance a)
    (far : limit < gap) :
    Best precedes k kept (subtree ++ discarded) := by
  refine ⟨best.1, ?_⟩
  intro a ha b hb
  rcases List.mem_append.mp hb with h | h
  · exact earlier _ _ (Nat.lt_of_le_of_lt (full a ha) (Nat.lt_of_lt_of_le far (lower b h)))
  · exact best.2 a ha b h

-- Exclude a row by position, never by equality of its coordinates.
def inRange (skip : Option Nat) (within : Nat → Bool) (ids : List Nat) :=
  ids.filter (fun i => some i != skip && within i)

theorem range_membership (skip : Option Nat) (within : Nat → Bool)
    (ids : List Nat) (i : Nat) :
    i ∈ inRange skip within ids ↔ i ∈ ids ∧ some i ≠ skip ∧ within i := by
  simp [inRange]

-- Each result row keeps its query identity even when its ID list is
-- empty. Flat hit pairs preserve the order and multiplicities of IDs.
theorem hit_subjects (rows : List (Nat × List Nat)) :
    (rows.flatMap (fun row => row.2.map (fun j => (row.1,j)))).map Prod.snd =
    rows.flatMap Prod.snd := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [ih, Function.comp_def]

def reciprocalPairs (left : List Nat) (forward reverse : Nat → List Nat) :=
  left.flatMap fun i =>
    ((forward i).filter fun j => (reverse j).contains i).map fun j => (i, j)

theorem mutual_membership (left : List Nat) (forward reverse : Nat → List Nat)
    (i j : Nat) :
    (i,j) ∈ reciprocalPairs left forward reverse ↔ i ∈ left ∧ j ∈ forward i ∧ i ∈ reverse j := by
  simp [reciprocalPairs]

-- Undirected union keeps a reciprocal edge once in each orientation.
def linked (rows : Nat → List Nat) (i j : Nat) : Prop :=
  j ∈ rows i ∨ i ∈ rows j

theorem linked_symm (rows : Nat → List Nat) (i j : Nat) :
    linked rows i j ↔ linked rows j i := or_comm

-- A row of the incidence relation includes the point itself at rank
-- zero. Visit only earlier owners of a common neighbor.
def touched (vertices : List Nat) (closed : Nat → List Nat) (i : Nat) :=
  (closed i).flatMap fun x =>
    vertices.filter fun j => decide (j < i) && decide (x ∈ closed j)

theorem touched_iff (vertices : List Nat) (closed : Nat → List Nat) (i j : Nat) :
    j ∈ touched vertices closed i ↔
      j ∈ vertices ∧ j < i ∧ ∃ x, x ∈ closed i ∧ x ∈ closed j := by
  simp only [touched, List.mem_flatMap, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hi, hj, lt, h⟩
    exact ⟨hj, lt, x, hi, h⟩
  · rintro ⟨hj, lt, x, hi, h⟩
    exact ⟨x, hi, hj, lt, h⟩

-- Accumulate one count and the smallest sum of the two ranks per
-- unordered pair. The first witness initializes the accumulator.
def addRank (s : Nat × Nat) (rank : Nat) := (s.1 + 1, min s.2 rank)

theorem rank_count (ranks : List Nat) (s : Nat × Nat) :
    (ranks.foldl addRank s).1 = s.1 + ranks.length := by
  induction ranks generalizing s with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, addRank, List.length_cons]
    omega

theorem rank_lower_bound (ranks : List Nat) (s : Nat × Nat) (b : Nat) :
    b ≤ (ranks.foldl addRank s).2 ↔ b ≤ s.2 ∧ ∀ r ∈ ranks, b ≤ r := by
  induction ranks generalizing s with
  | nil => simp
  | cons r rs ih => simp [ih, addRank, Nat.le_min, and_assoc]

end Yulang.BiocNeighbors
