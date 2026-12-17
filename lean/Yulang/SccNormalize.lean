import Yulang.SccSweepWork

/-! Deterministic adjacency lists without a comparison sort. Collect
the sources at each destination, then enumerate destinations in index
order. Each repeated edge is adjacent to its other occurrences in its
output row, so a single comparison with the last emitted item suffices.
Lean conses onto lists and reverses once, Rust appends to vectors. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep

open Components (Edge edges mem_edges transpose transpose_edge)
open Local (arcCount)
variable {g : Graph} {i j : Nat}

private def put (j : Nat) (xs : List Nat) :=
  if xs.head? = some j then xs else j :: xs

private theorem mem_put (k : Nat) (xs : List Nat) : j ∈ put k xs ↔ j = k ∨ j ∈ xs := by
  unfold put
  split
  · rename_i same
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases Option.some.inj same
      simp
  · simp

private theorem ordered_put {k : Nat} {xs : List Nat} (ord : xs.Pairwise (· > ·))
    (small : ∀ j ∈ xs, j ≤ k) : (put k xs).Pairwise (· > ·) := by
  unfold put
  split
  · exact ord
  · rename_i diff
    refine List.pairwise_cons.mpr ⟨?_, ord⟩
    intro j mem
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have first : x < k := Nat.lt_of_le_of_ne (small x (.head _))
        (fun eq => diff (congrArg some eq))
      rcases List.mem_cons.mp mem with rfl | later
      · exact first
      · exact Nat.lt_trans ((List.pairwise_cons.mp ord).1 _ later) first

private def write (g : Graph) (e : Edge) : Graph := g.modify e.2 (put e.1)

private theorem write_at (g : Graph) (e : Edge) (i : Nat) :
    next (write g e) i =
      if e.2 = i ∧ i < g.size then put e.1 (next g i) else next g i := by
  by_cases eq : e.2 = i
  · subst i
    by_cases hi : e.2 < g.size
    · simp [next, write, Array.getElem_modify, hi]
    · simp [next, write, hi]
  · simp [next, write, Array.getElem?_modify, eq]

private theorem at_index (es : List Edge) (g : Graph) :
    (es.foldl write g).size = g.size ∧ ∀ i j,
      j ∈ next (es.foldl write g) i ↔ j ∈ next g i ∨ i < g.size ∧ (j, i) ∈ es := by
  induction es generalizing g with
  | nil => simp
  | cons e es ih =>
    obtain ⟨size, result⟩ := ih (write g e)
    refine ⟨size.trans Array.size_modify, ?_⟩
    intro i j
    rw [List.foldl_cons, result, write_at,
      show (write g e).size = g.size from Array.size_modify, List.mem_cons, Prod.ext_iff]
    split
    · rename_i yes
      rw [mem_put]
      simp [yes.2, yes.1, or_assoc, or_left_comm, or_comm]
    · rename_i no
      by_cases hi : i < g.size
      · have ne : i ≠ e.2 := fun eq => no ⟨eq.symm, hi⟩
        simp [hi, ne]
      · simp [hi]

private theorem ordered (es : List Edge)
    (pairs : es.Pairwise (fun x y => x.1 ≤ y.1))
    (ord : ∀ i, (next g i).Pairwise (· > ·))
    (small : ∀ i j, j ∈ next g i → ∀ e ∈ es, j ≤ e.1) :
    ∀ i, (next (es.foldl write g) i).Pairwise (· > ·) := by
  induction es generalizing g with
  | nil => exact ord
  | cons e es ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp pairs
    refine ih later ?_ ?_
    · intro i
      rw [write_at]
      split
      · exact ordered_put (ord _) (fun _ mem => small _ _ mem e (.head _))
      · exact ord _
    · intro i j mem k hit
      rw [write_at] at mem
      split at mem
      · rcases (mem_put ..).mp mem with rfl | old
        · exact first k hit
        · exact small i _ old k (.tail _ hit)
      · exact small i _ mem k (.tail _ hit)

private theorem in_order (g : Graph) : (edges g).Pairwise (fun x y => x.1 ≤ y.1) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (by simp)
  · apply List.pairwise_iff_getElem.mpr
    intro i j _ _ lt x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simpa using Nat.le_of_lt lt

def normalize (g : Graph) : Graph :=
  ((edges (transpose g)).foldl write (Array.replicate g.size [])).map List.reverse

@[simp] theorem normalize_size (g : Graph) : (normalize g).size = g.size := by
  rw [normalize, Array.size_map, (at_index ..).1, Array.size_replicate]

private theorem reversed (g : Graph) (i : Nat) :
    next (g.map List.reverse) i = (next g i).reverse := by
  by_cases hi : i < g.size <;> simp [next, hi]

theorem normalize_mem (valid : Bounded g) : j ∈ next (normalize g) i ↔ j ∈ next g i := by
  rw [normalize, reversed, List.mem_reverse, (at_index ..).2, Array.size_replicate,
    mem_edges, transpose_edge valid]
  by_cases hi : i < g.size
  · simp [next, hi]
  · have miss : j ∉ next g i := fun mem => hi (source_lt mem)
    simp [next, hi]

theorem normalize_sorted (g : Graph) (i : Nat) :
    (next (normalize g) i).Pairwise (· < ·) := by
  rw [normalize, reversed, List.pairwise_reverse]
  apply ordered _ (in_order _)
  · intro j
    by_cases hj : j < g.size <;> simp [next, hj]
  · intro j k mem
    by_cases hj : j < g.size <;> simp [next, hj] at mem

/-- This characterizes a normalized row independently of the algorithm.
In particular already increasing rows can be left in place. -/
theorem canonical {xs : List Nat} (valid : Bounded g) (order : xs.Pairwise (· < ·))
    (same : ∀ j, j ∈ xs ↔ j ∈ next g i) : xs = next (normalize g) i := by
  have sorted := normalize_sorted g i
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b))
    order sorted ?_
  exact (List.perm_ext_iff_of_nodup (order.imp Nat.ne_of_lt) (sorted.imp Nat.ne_of_lt)).mpr
    fun j => (same j).trans (normalize_mem valid).symm

/-- Two enumerations of the vertex array and one enumeration of each
adjacency entry in both directions. At most one output item per visit. -/
def normalizationScans (g : Graph) :=
  g.size + (edges g).length + (transpose g).size + (edges (transpose g)).length

theorem normalization_bound (g : Graph) :
    normalizationScans g ≤ 2 * (g.size + arcCount g) := by
  rw [normalizationScans, Local.edge_count, Local.edge_count,
    show (transpose g).size = g.size from Components.size_scatter ..]
  have := Local.transpose_le g
  omega

end Yulang.UnifiedInference.SccProjection.Sweep
