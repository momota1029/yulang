import Yulang.SccCache

/-! Shared paths used to check a collapse trace. Two traversals on the
edges internal to a final root suffice, even for long chains of aliases. -/
namespace Yulang.UnifiedInference.SccProjection.Local

open Components (edges mem_edges scatter mem_scatter transpose transpose_path size_scatter)

variable {g : Graph} {i j : Nat} {ss : List Nat}

/-- The new last vertex fans out to every source. It is not an original
vertex and cannot be reached by an edge of the original graph. -/
def flood (g : Graph) (ss : List Nat) : Seen := reachable (g.push ss) g.size

theorem flood_iff (hi : i < g.size) :
    i ∈ flood g ss ↔ ∃ s ∈ ss, Path g s i := by
  rw [flood, mem_reachable]
  constructor
  · intro path
    induction path with
    | start => exact (Nat.lt_irrefl _ hi).elim
    | @step x y _ edge ih =>
      rw [next, Array.getElem?_push] at edge
      split at edge
      · exact ⟨_, edge, .start⟩
      · have e : y ∈ next g x := edge
        obtain ⟨s, mem, prior⟩ := ih (source_lt e)
        exact ⟨s, mem, .step prior e⟩
  · rintro ⟨s, mem, path⟩
    induction path with
    | start => exact .step .start (by simpa [next, Array.getElem?_push] using mem)
    | step _ edge ih =>
      have earlier := source_lt edge
      apply Path.step (ih earlier)
      simpa [next, Array.getElem?_push, Nat.ne_of_lt earlier] using edge

variable (t : Trace)

/-- Edges inside a final root class. A class can contain several SCCs. -/
def interior : Graph :=
  scatter t.before.size ((edges t.before).filter fun e => t.root e.1 == t.root e.2)

def fixed : List Nat := (List.range t.before.size).filter fun i => t.root i == i

def outward : Seen := flood (interior t) (fixed t)

def inward : Seen := flood (transpose (interior t)) (fixed t)

@[simp] theorem interior_size : (interior t).size = t.before.size := size_scatter _ _

theorem interior_edge : j ∈ next (interior t) i ↔ j ∈ next t.before i ∧ t.root i = t.root j := by
  rw [interior, mem_scatter, List.mem_filter, mem_edges, beq_iff_eq]
  exact and_iff_right_of_imp fun edge => source_lt edge.1

theorem interior_bounded (valid : Bounded t.before) : Bounded (interior t) := by
  intro a b edge
  rw [interior_size]
  exact valid ((interior_edge t).mp edge).1

theorem interior_path (path : Path (interior t) i j) :
    Path t.before i j ∧ t.root i = t.root j := by
  induction path with
  | start => exact ⟨.start, rfl⟩
  | step _ edge ih =>
    obtain ⟨old, same⟩ := (interior_edge t).mp edge
    exact ⟨.step ih.1 old, ih.2.trans same⟩

private theorem is_fixed : i ∈ fixed t ↔ i < t.before.size ∧ t.root i = i := by
  simp [fixed]

/-- Exactly the members reachable from their representative without
leaving the class. Incoming aliases need not be in this set. -/
theorem outward_iff (hi : i < t.before.size) (root : t.root i < t.before.size) :
    i ∈ outward t ↔ Path (interior t) (t.root i) i := by
  rw [outward, flood_iff (by simpa using hi)]
  constructor
  · rintro ⟨s, mem, path⟩
    rw [← (interior_path t path).2, ((is_fixed t).mp mem).2]
    exact path
  · intro path
    exact ⟨_, (is_fixed t).mpr ⟨root, (interior_path t path).2⟩, path⟩

/-- Every original vertex must still be able to reach its final root. -/
theorem inward_iff (valid : Bounded t.before) (hi : i < t.before.size)
    (root : t.root i < t.before.size) :
    i ∈ inward t ↔ Path (interior t) i (t.root i) := by
  have smaller : i < (transpose (interior t)).size := by simpa [transpose] using hi
  rw [inward, flood_iff smaller]
  simp only [transpose_path (interior_bounded t valid)]
  constructor
  · rintro ⟨s, mem, path⟩
    rw [(interior_path t path).2, ((is_fixed t).mp mem).2]
    exact path
  · intro path
    exact ⟨_, (is_fixed t).mpr ⟨root, (interior_path t path).2.symm⟩, path⟩

end Yulang.UnifiedInference.SccProjection.Local
