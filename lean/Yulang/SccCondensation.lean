import Yulang.SccComponents

/-! Condense all strongly connected components. The quotient uses the
original numbering with nonrepresentative rows left empty. The seed
list is kept verbatim, even when several seeds share a representative. -/
namespace Yulang.UnifiedInference.SccProjection.Components

variable {g : Graph} {i j : Nat}

def condense (g : Graph) (a : Array Nat) : Graph :=
  let projected := (edges g).map fun (x, y) => (read a x, read a y)
  scatter g.size (projected.filter fun (x, y) => x != y)

@[simp] theorem size_condense (g : Graph) (a : Array Nat) :
    (condense g a).size = g.size := size_scatter _ _

theorem edge_iff (valid : Bounded g) :
    j ∈ next (condense g (roots g)) i ↔ i ≠ j ∧
    ∃ x y, y ∈ next g x ∧ read (roots g) x = i ∧ read (roots g) y = j := by
  rw [condense, mem_scatter, List.mem_filter]
  constructor
  · rintro ⟨_, hit, ne⟩
    obtain ⟨⟨x, y⟩, edge, eq⟩ := List.mem_map.mp hit
    exact ⟨bne_iff_ne.mp ne, x, y, mem_edges.mp edge, Prod.mk.inj eq⟩
  · rintro ⟨ne, x, y, edge, rfl, rfl⟩
    exact ⟨root_lt valid (source_lt edge),
      List.mem_map.mpr ⟨(x, y), mem_edges.mpr edge, rfl⟩, bne_iff_ne.mpr ne⟩

theorem bounded (valid : Bounded g) : Bounded (condense g (roots g)) := by
  intro i j edge
  obtain ⟨_, x, y, present, _, rfl⟩ := (edge_iff valid).mp edge
  rw [size_condense]
  exact root_lt valid (valid present)

theorem lift_path (valid : Bounded g) (p : Path (condense g (roots g)) i j) : Path g i j := by
  induction p with
  | start => exact .start
  | step _ edge ih =>
    obtain ⟨_, x, y, present, rfl, rfl⟩ := (edge_iff valid).mp edge
    exact (Path.step (ih.trans (within valid x).2) present).trans (within valid y).1

/-- There is no path back across even one edge of the quotient. -/
theorem acyclic (valid : Bounded g) (edge : j ∈ next (condense g (roots g)) i) :
    ¬ Path (condense g (roots g)) j i := by
  intro back
  obtain ⟨ne, x, y, present, rfl, rfl⟩ := (edge_iff valid).mp edge
  exact ne ((same_root valid).mpr ⟨.step .start present,
    (within valid y).1.trans ((lift_path valid back).trans (within valid x).2)⟩)

theorem paths (valid : Bounded g) (i j : Nat) :
    Path g i j ↔ Path (condense g (roots g)) (read (roots g) i) (read (roots g) j) := by
  constructor
  · intro p
    induction p with
    | start => exact .start
    | @step x y _ edge ih =>
      by_cases eq : read (roots g) x = read (roots g) y
      · rw [← eq]
        exact ih
      · exact .step ih ((edge_iff valid).mpr ⟨eq, x, y, edge, rfl, rfl⟩)
  · intro p
    exact (within valid i).1.trans ((lift_path valid p).trans (within valid j).2)

def project (g : Graph) (seeds : List Nat) : Trace :=
  let a := roots g
  ⟨g, seeds, a, condense g a⟩

theorem supports (valid : Bounded g) (seeds : List Nat) (i : Nat) :
    ∃ xs, (project g seeds).supports false i = some xs ∧
      (project g seeds).supports true i = some xs := by
  obtain ⟨before, raw⟩ := search_total g i
  obtain ⟨after, compact⟩ := search_total (condense g (roots g)) (read (roots g) i)
  simp [Trace.supports, project, Trace.root, ← read.eq_def, raw, compact]
  apply List.filter_congr
  intro j _
  exact Bool.eq_iff_iff.mpr (by
    simp only [Std.HashSet.contains_iff_mem, search_exact compact, search_exact raw, paths valid])

private theorem all_bounds (valid : Bounded g) :
    g.all (fun xs => xs.all (fun j => decide (j < g.size))) = true := by
  refine Array.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => decide_eq_true ?_
  apply valid (i := i)
  simpa [next, hi] using hj

/-- Fully executable construction. Only input well-formedness is
assumed, and the existing checker succeeds with its own search budget. -/
theorem accepts (valid : Bounded g) {seeds : List Nat} (bounds : ∀ s ∈ seeds, s < g.size) :
    (project g seeds).accepts = true := by
  simp only [Trace.accepts, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨beq_iff_eq.mpr (size_condense g _), beq_iff_eq.mpr (size_roots valid)⟩,
    ?_⟩, ?_⟩, all_bounds valid⟩, ?_⟩, ?_⟩
  · refine Array.all_eq_true.mpr fun i hi => decide_eq_true ?_
    change i < (roots g).size at hi
    have h := root_lt valid (show i < g.size by rwa [size_roots valid] at hi)
    simpa [project, read, hi] using h
  · exact List.all_eq_true.mpr fun s mem => decide_eq_true (bounds s mem)
  · refine Array.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => decide_eq_true ?_
    rw [show (project g seeds).before.size = (project g seeds).after.size from (size_condense g _).symm]
    apply bounded valid (i := i)
    change i < (condense g (roots g)).size at hi
    unfold next
    rw [Array.getElem?_eq_getElem hi]
    exact hj
  · refine List.all_eq_true.mpr fun i _ => ?_
    obtain ⟨xs, raw, compact⟩ := supports valid seeds i
    simp [raw, compact]

end Yulang.UnifiedInference.SccProjection.Components
