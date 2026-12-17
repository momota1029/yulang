import Yulang.SccSweep

/-! The ordering property needed by the second pass of Kosaraju.
When a vertex finishes, either everything reachable from it has already
finished, or some vertex of its own SCC has yet to finish. This weaker
per-vertex property suffices even when members interleave in the order. -/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju

/-- Reverse finish order of a DFS on g. The head is the last finish. -/
inductive Ordered (g : Graph) : List Nat → Prop where
  | nil : Ordered g []
  | cons {i rest} (head : ∀ j, Path g i j →
      j ∈ i :: rest ∨ ∃ k, Mutual g i k ∧ k ∉ i :: rest)
      (tail : Ordered g rest) : Ordered g (i :: rest)

variable {g : Graph} {i j : Nat} {xs : List Nat}

/-- If an entire component is in a suffix, everything it reaches
belongs to that suffix. Consider its first member in the suffix. -/
theorem Ordered.closed (order : Ordered g xs) (inside : ∀ k, Mutual g i k → k ∈ xs)
    (path : Path g i j) : j ∈ xs := by
  induction order with
  | nil => cases inside i (Mutual.refl g i)
  | @cons a rest head _ ih =>
    by_cases same : Mutual g i a
    · rcases head j (same.2.trans path) with hit | ⟨k, member, miss⟩
      · exact hit
      · exact (miss (inside k (same.trans member))).elim
    · apply List.mem_cons_of_mem
      exact ih fun k member => (List.mem_cons.mp (inside k member)).resolve_left
        (fun eq => same (eq ▸ member))

/-- Scatter prepends each predecessor. Reverse each row to restore
the source order used by the transpose traversal. -/
def reverse (g : Graph) : Graph := (Components.transpose g).map List.reverse

@[simp] theorem reverse_size (g : Graph) : (reverse g).size = g.size := by
  simp [reverse, Components.transpose]

private theorem stable (es : List Components.Edge) (base : Graph) (hi : i < base.size) :
    (next (es.foldl (fun t e => t.modify e.2 (e.1 :: ·)) base) i).reverse =
      (next base i).reverse ++ (es.filter fun e => e.2 == i).map Prod.fst := by
  induction es generalizing base with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by simpa using hi)]
    by_cases eq : e.2 = i
    · simp [next, hi, eq, Array.getElem_modify]
    · simp [next, hi, eq, Array.getElem_modify]

/-- The second occurrence of an edge is not discarded. Predecessors
appear in order of the original source rows, including repetitions. -/
theorem predecessors (hi : i < g.size) :
    next (reverse g) i = ((Components.edges g).filter fun e => e.2 == i).map Prod.fst := by
  have eq : next (reverse g) i = (next (Components.transpose g) i).reverse := by
    rw [next, reverse, Array.getElem?_map, next]
    cases (Components.transpose g)[i]? <;> rfl
  rw [eq, Components.transpose, Components.scatter, List.foldl_map]
  exact (stable (Components.edges g) (Array.replicate g.size []) (by simpa using hi)).trans
    (by simp [next, hi])

theorem reverse_edge (valid : Bounded g) :
    j ∈ next (reverse g) i ↔ i ∈ next g j := by
  rw [← Components.transpose_edge valid, reverse, next, next, Array.getElem?_map]
  cases (Components.transpose g)[i]? <;> simp

theorem reverse_bounded (valid : Bounded g) : Bounded (reverse g) := by
  intro a b edge
  rw [reverse_size]
  exact source_lt ((reverse_edge valid).mp edge)

theorem reverse_path (valid : Bounded g) :
    Path (reverse g) i j ↔ Path g j i := by
  constructor
  · intro p
    induction p with
    | start => exact .start
    | step _ edge ih => exact Path.trans (.step .start ((reverse_edge valid).mp edge)) ih
  · intro p
    induction p with
    | start => exact .start
    | step _ edge ih => exact Path.trans (.step .start ((reverse_edge valid).mpr edge)) ih

/-- The first unseen vertex cannot reach an unseen external component.
This is the dependency-first direction for the original graph. -/
theorem sink {done : Nat → Prop} (valid : Bounded g)
    (ordered : Ordered (reverse g) (i :: xs)) (fresh : i ∉ xs)
    (covered : ∀ k, k < g.size → ¬ done k → k ∈ i :: xs)
    (closed : ∀ a b, done a → Path g a b → done b) (hi : i < g.size)
    (path : Path g i j) : done j ∨ Mutual g i j := by
  by_cases old : done j
  · exact .inl old
  by_cases same : Mutual g i j
  · exact .inr same
  cases ordered with
  | cons _ tail =>
    apply False.elim
    apply fresh
    refine tail.closed (i := j) ?_ ((reverse_path valid).mpr path)
    intro k member
    have jk := (reverse_path valid).mp member.2
    have kj := (reverse_path valid).mp member.1
    have hit := covered k ((path.trans jk).lt valid hi) (fun h => old (closed _ _ h kj))
    exact (List.mem_cons.mp hit).resolve_left (fun eq => same ⟨path, eq ▸ jk⟩)

end Yulang.UnifiedInference.SccProjection.Kosaraju
