import Yulang.SccEdges

/-! Pick the first still unassigned vertex as a pivot. The intersection
of its forward and backward searches is exactly its component. The
transpose is built once and each component triggers two searches.
This reference construction can traverse the whole graph per component.
The external trace checker also accepts other algorithms. -/
namespace Yulang.UnifiedInference.SccProjection

variable {g : Graph} {i j k : Nat}

def Mutual (g : Graph) (i j : Nat) := Path g i j ∧ Path g j i

theorem Mutual.refl (g : Graph) (i : Nat) : Mutual g i i := ⟨.start, .start⟩

theorem Mutual.symm (h : Mutual g i j) : Mutual g j i := ⟨h.2, h.1⟩

theorem Mutual.trans (h : Mutual g i j) (f : Mutual g j k) : Mutual g i k :=
  ⟨h.1.trans f.1, f.2.trans h.2⟩

namespace Components

def members (g back : Graph) (i : Nat) : List Nat :=
  let reverse := reachable back i
  (reachable g i).toList.filter reverse.contains

theorem mem_members (valid : Bounded g) :
    j ∈ members g (transpose g) i ↔ Mutual g i j := by
  simp [members, Std.HashSet.mem_toList, Std.HashSet.contains_iff_mem,
    mem_reachable, transpose_path valid, Mutual]

def read (a : Array Nat) (i : Nat) := a[i]?.getD i

private def mark (pivot : Nat) (a : Array Nat) (xs : List Nat) :=
  xs.foldl (fun t i => t.setIfInBounds i pivot) a

private theorem mark_spec (pivot : Nat) (a : Array Nat) (xs : List Nat) :
    (mark pivot a xs).size = a.size ∧ ∀ i,
      read (mark pivot a xs) i = if i ∈ xs ∧ i < a.size then pivot else read a i := by
  induction xs generalizing a with
  | nil => simp [mark]
  | cons x xs ih =>
    obtain ⟨size, atIndex⟩ := ih (a.setIfInBounds x pivot)
    refine ⟨size.trans Array.size_setIfInBounds, ?_⟩
    intro i
    rw [show mark pivot a (x :: xs) = mark pivot (a.setIfInBounds x pivot) xs from rfl,
      atIndex, Array.size_setIfInBounds]
    by_cases hi : i < a.size
    · by_cases same : i = x
      · subst x
        simp only [read, Array.getElem?_setIfInBounds]
        simp [hi]
      · simp only [read, Array.getElem?_setIfInBounds]
        simp [same, Ne.symm same, hi]
    · simp [hi, read]

private def assign (g back : Graph) (a : Array Nat) (i : Nat) :=
  if read a i = i then mark i a (members g back i) else a

/-- For each vertex already processed all members agree on their root.
An unprocessed vertex may already have been assigned by an earlier pivot. -/
private def Grouped (g : Graph) (a : Array Nat) (i : Nat) :=
  ∀ j, Mutual g i j → read a j = read a i

private structure Stable (g : Graph) (a : Array Nat) : Prop where
  size : a.size = g.size
  within : ∀ i, Mutual g i (read a i)
  grouped : ∀ i, read a i ≠ i → Grouped g a i

variable {a : Array Nat}

private theorem pivot (valid : Bounded g) (stable : Stable g a) (hi : i < g.size) :
    let b := assign g (transpose g) a i
    Stable g b ∧ ∀ j, j = i ∨ Grouped g a j → Grouped g b j := by
  unfold assign
  split
  · let xs := members g (transpose g) i
    let b := mark i a xs
    have hit (j) (same : Mutual g i j) : read b j = i :=
      (mark_spec i a xs).2 j |>.trans (ite_eq_left
        ⟨(mem_members valid).mpr same, stable.size.symm ▸ same.1.lt valid hi⟩)
    have miss (j) (diff : ¬ Mutual g i j) : read b j = read a j :=
      (mark_spec i a xs).2 j |>.trans (ite_eq_right fun h => diff ((mem_members valid).mp h.1))
    have agree (j) (same : Mutual g i j ∨ Grouped g a j) : Grouped g b j := by
      intro k edge
      by_cases found : Mutual g i j
      · exact (hit k (found.trans edge)).trans (hit j found).symm
      · rw [miss j found, miss k (fun h => found (h.trans edge.symm))]
        exact same.resolve_left found k edge
    refine ⟨⟨(mark_spec i a xs).1.trans stable.size, ?_, ?_⟩, ?_⟩
    · intro j
      by_cases same : Mutual g i j
      · exact (hit j same).symm ▸ same.symm
      · rw [miss j same]
        exact stable.within j
    · intro j moved
      apply agree
      by_cases same : Mutual g i j
      · exact .inl same
      · exact .inr (stable.grouped j (by rw [miss j same] at moved; exact moved))
    · intro j h
      rcases h with rfl | grouped
      · exact agree _ (.inl (Mutual.refl _ _))
      · exact agree j (.inr grouped)
  · rename_i moved
    refine ⟨stable, fun j h => ?_⟩
    rcases h with rfl | grouped
    · exact stable.grouped _ moved
    · exact grouped

private theorem process (valid : Bounded g) (stable : Stable g a) (xs : List Nat)
    (bounds : ∀ i ∈ xs, i < g.size) :
    let b := xs.foldl (assign g (transpose g)) a
    Stable g b ∧ ∀ i, i ∈ xs ∨ Grouped g a i → Grouped g b i := by
  induction xs generalizing a with
  | nil => exact ⟨stable, fun i h => h.resolve_left (by simp)⟩
  | cons i xs ih =>
    obtain ⟨ok, visit⟩ := pivot valid stable (bounds i (.head _))
    obtain ⟨final, keep⟩ := ih ok fun j h => bounds j (.tail _ h)
    refine ⟨final, fun j h => keep j ?_⟩
    rcases h with here | earlier
    · rcases List.mem_cons.mp here with eq | rest
      · exact .inr (visit j (.inl eq))
      · exact .inl rest
    · exact .inr (visit j (.inr earlier))

def roots (g : Graph) : Array Nat :=
  (List.range g.size).foldl (assign g (transpose g)) (Array.range g.size)

private theorem complete (valid : Bounded g) : Stable g (roots g) ∧ ∀ i, Grouped g (roots g) i := by
  have initial : Stable g (Array.range g.size) := by
    have start (i : Nat) : read (Array.range g.size) i = i := by
      rw [read, Array.getElem?_range]
      split <;> rfl
    exact ⟨Array.size_range, fun i => by rw [start]; exact Mutual.refl _ _,
      fun i moved => (moved (start i)).elim⟩
  obtain ⟨ok, visited⟩ := process valid initial (List.range g.size) fun _ => List.mem_range.mp
  refine ⟨ok, fun i j same => ?_⟩
  by_cases h : i < g.size
  · exact visited i (.inl (List.mem_range.mpr h)) j same
  · cases same.2 with
    | start => rfl
    | step _ edge => exact (h (valid edge)).elim

theorem size_roots (valid : Bounded g) : (roots g).size = g.size := (complete valid).1.size

theorem within (valid : Bounded g) (i : Nat) : Mutual g i (read (roots g) i) :=
  (complete valid).1.within i

theorem root_lt (valid : Bounded g) (hi : i < g.size) : read (roots g) i < g.size :=
  (within valid i).1.lt valid hi

theorem same_root (valid : Bounded g) :
    read (roots g) i = read (roots g) j ↔ Mutual g i j := by
  constructor
  · intro eq
    have step := within valid i
    rw [eq] at step
    exact step.trans (within valid j).symm
  · intro same
    exact ((complete valid).2 i j same).symm

theorem idempotent (valid : Bounded g) (i : Nat) :
    read (roots g) (read (roots g) i) = read (roots g) i :=
  (same_root valid).mpr (within valid i).symm

end Components

end Yulang.UnifiedInference.SccProjection
