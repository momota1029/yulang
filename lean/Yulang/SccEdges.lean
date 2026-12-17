import Yulang.SccSearch

/-! Adjacency lists for both directions. Reversal and condensation use
the same scatter pass. Order and repeated edges are immaterial to paths. -/
namespace Yulang.UnifiedInference.SccProjection

def Bounded (g : Graph) := ∀ ⦃i j : Nat⦄, j ∈ next g i → j < g.size

variable {g : Graph} {i j : Nat}

theorem source_lt (edge : j ∈ next g i) : i < g.size := by
  apply Nat.lt_of_not_ge
  intro h
  simp [next, h] at edge

theorem Path.lt (path : Path g i j) (valid : Bounded g) (start : i < g.size) : j < g.size := by
  cases path with
  | start => exact start
  | step _ edge => exact valid edge

namespace Components

abbrev Edge := Nat × Nat

def edges (g : Graph) : List Edge :=
  (List.range g.size).flatMap fun i => (next g i).map (i, ·)

theorem mem_edges : (i, j) ∈ edges g ↔ j ∈ next g i := by
  simp [edges, and_iff_right_of_imp source_lt]

private def add (g : Graph) (e : Edge) := g.modify e.1 (e.2 :: ·)

private theorem add_iff (e : Edge) :
    j ∈ next (add g e) i ↔ j ∈ next g i ∨ i < g.size ∧ e = (i, j) := by
  obtain ⟨a, b⟩ := e
  by_cases same : a = i
  · subst a
    by_cases h : i < g.size
    · simp [add, next, Array.getElem_modify, h, eq_comm, or_comm]
    · simp [add, next, h]
  · simp [add, next, Array.getElem?_modify, same]

private theorem fold_edges (es : List Edge) (g : Graph) :
    (es.foldl add g).size = g.size ∧
    ∀ i j, j ∈ next (es.foldl add g) i ↔ j ∈ next g i ∨ i < g.size ∧ (i, j) ∈ es := by
  induction es generalizing g with
  | nil => simp
  | cons e es ih =>
    obtain ⟨size, mem⟩ := ih (add g e)
    rw [List.foldl_cons]
    refine ⟨size.trans Array.size_modify, ?_⟩
    intro i j
    rw [mem, add_iff, List.mem_cons, eq_comm (a := (i, j))]
    unfold add
    rw [Array.size_modify]
    simp [or_assoc, and_or_left]

def scatter (n : Nat) (es : List Edge) : Graph :=
  es.foldl add (Array.replicate n [])

@[simp] theorem size_scatter (n : Nat) (es : List Edge) : (scatter n es).size = n :=
  (fold_edges es _).1.trans Array.size_replicate

theorem mem_scatter {n : Nat} {es : List Edge} :
    j ∈ next (scatter n es) i ↔ i < n ∧ (i, j) ∈ es := by
  rw [scatter, (fold_edges es _).2]
  by_cases h : i < n <;> simp [next, h]

def transpose (g : Graph) : Graph := scatter g.size ((edges g).map Prod.swap)

theorem transpose_edge (valid : Bounded g) :
    j ∈ next (transpose g) i ↔ i ∈ next g j := by
  rw [transpose, mem_scatter]
  constructor
  · rintro ⟨_, hit⟩
    obtain ⟨⟨x, y⟩, edge, eq⟩ := List.mem_map.mp hit
    cases eq
    exact mem_edges.mp edge
  · intro hit
    exact ⟨valid hit, List.mem_map.mpr ⟨(j, i), mem_edges.mpr hit, rfl⟩⟩

theorem transpose_path (valid : Bounded g) :
    Path (transpose g) i j ↔ Path g j i := by
  constructor
  · intro path
    induction path with
    | start => exact .start
    | step _ edge ih => exact Path.trans (.step .start ((transpose_edge valid).mp edge)) ih
  · intro path
    induction path with
    | start => exact .start
    | step _ edge ih => exact Path.trans (.step .start ((transpose_edge valid).mpr edge)) ih

end Components

end Yulang.UnifiedInference.SccProjection
