import Yulang.OutputShare

/-!
# Two observations of one receiver cone

On a fixed graph and a fixed assignment of lower bounds, receiver_bound
joins all reachable lowers. After the local shape checks, record_kind
only tests whether any such lower is nonempty. The same cached join
answers both queries. This does not cover any per-vertex side effects
of receiver_evidence or reuse after a change to the graph or bounds.
-/
namespace Yulang.UnifiedInference.ReceiverCone

open SccProjection
open SccProjection.Region (Lower visit)
open AssociatedBounds.OutputShare (Frontier)

/-- Even for a noncanonical input, downward closure retains each set bit. -/
theorem empty_iff (x : Lower) : x = Lower.empty ↔ ∀ t, ¬x.Has t := by
  constructor
  · rintro rfl
    exact Lower.has_empty
  · intro none
    have bits : x.scalars = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have h := none (.scalar i)
      simp only [Lower.Has, Lower.downward, BitVec.getLsbD_or, Bool.or_eq_true,
        not_or] at h
      simp [Bool.eq_false_iff.mpr h.1]
    have unit : x.unit = false := Bool.eq_false_iff.mpr (none .unit)
    have range : x.range = false := Bool.eq_false_iff.mpr (none .range)
    cases x
    simp_all [Lower.empty]

theorem folded (xs : List Lower) :
    (xs.foldl Lower.join Lower.empty).Normal ∧
      ∀ t, (xs.foldl Lower.join Lower.empty).Has t ↔ ∃ x ∈ xs, x.Has t := by
  suffices aux : ∀ start : Lower, start.Normal →
      (xs.foldl Lower.join start).Normal ∧
      ∀ t, (xs.foldl Lower.join start).Has t ↔ start.Has t ∨ ∃ x ∈ xs, x.Has t by
    simpa only [Lower.has_empty, false_or] using aux Lower.empty Lower.normal_empty
  induction xs with
  | nil => intro start h; simp [h]
  | cons x xs ih =>
    intro start _
    obtain ⟨normal, tags⟩ := ih (start.join x) (Lower.normal_join ..)
    refine ⟨normal, fun t => ?_⟩
    rw [List.foldl_cons, tags, Lower.has_join]
    simp [or_assoc]

theorem fold_empty_iff (xs : List Lower) :
    xs.foldl Lower.join Lower.empty = Lower.empty ↔ ∀ x ∈ xs, x = Lower.empty := by
  rw [empty_iff]
  constructor
  · intro none x hx
    exact (empty_iff x).mpr fun t yes => none t (((folded xs).2 t).mpr ⟨x,hx,yes⟩)
  · intro all t yes
    obtain ⟨x,hx,hit⟩ := ((folded xs).2 t).mp yes
    exact (empty_iff x).mp (all x hx) t hit

/-- The stored canonical value is independent of duplicates and order. -/
theorem fold_congr {xs ys : List Lower} (cover : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.foldl Lower.join Lower.empty = ys.foldl Lower.join Lower.empty := by
  apply Lower.equal (folded xs).1 (folded ys).1
  intro t
  simp only [(folded xs).2, (folded ys).2, cover]

def scan (lower : Nat → Lower) (xs : List Nat) :=
  xs.foldl (fun acc i => acc.join (lower i)) Lower.empty

theorem scan_tags (lower : Nat → Lower) (xs : List Nat) (t : Lower.Tag) :
    (scan lower xs).Has t ↔ ∃ i ∈ xs, (lower i).Has t := by
  have h := (folded (xs.map lower)).2 t
  rw [List.foldl_map] at h
  rw [scan, h]
  constructor
  · rintro ⟨x,hx,tag⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,hi,tag⟩
  · rintro ⟨i,hi,tag⟩
    exact ⟨lower i,List.mem_map.mpr ⟨i,hi,rfl⟩,tag⟩

theorem scan_nonempty (lower : Nat → Lower) (xs : List Nat) :
    scan lower xs ≠ Lower.empty ↔ ∃ i ∈ xs, lower i ≠ Lower.empty := by
  have h : scan lower xs = Lower.empty ↔ ∀ i ∈ xs, lower i = Lower.empty := by
    simpa [scan, List.foldl_map] using fold_empty_iff (xs.map lower)
  rw [ne_eq, h]
  constructor
  · intro no
    apply Classical.byContradiction
    exact fun miss => no fun i hi => Classical.byContradiction fun ne => miss ⟨i,hi,ne⟩
  · rintro ⟨i,hi,ne⟩ all
    exact ne (all i hi)

def reuse (lower saved : Nat → Lower) (fresh roots : List Nat) : Lower :=
  (fresh.map lower ++ roots.map saved).foldl Lower.join Lower.empty

variable {g : Graph} {s : Nat} {lower saved : Nat → Lower} {fresh roots : List Nat}

/-- Only the covered set of vertices matters. The parts can overlap, and
their order may differ from the original traversal. -/
theorem reuse_cover {xs : List Nat}
    (cache : ∀ r ∈ roots, saved r = scan lower (visit g r))
    (cover : ∀ i, i ∈ roots.flatMap (visit g) ++ fresh ↔ i ∈ xs) :
    reuse lower saved fresh roots = scan lower xs := by
  apply Lower.equal (folded _).1 (by simpa only [scan, List.foldl_map] using (folded (xs.map lower)).1)
  intro t
  rw [(folded _).2, scan_tags]
  simp only [List.mem_append, List.mem_map, ← cover, List.mem_flatMap]
  constructor
  · rintro ⟨x, (⟨i,hi,rfl⟩ | ⟨r,hr,rfl⟩), hit⟩
    · exact ⟨i,.inr hi,hit⟩
    · rw [cache r hr, scan_tags] at hit
      obtain ⟨i,hi,tag⟩ := hit
      exact ⟨i,.inl ⟨r,hr,hi⟩,tag⟩
  · rintro ⟨i,(⟨r,hr,hi⟩ | hi),hit⟩
    · refine ⟨saved r,.inr ⟨r,hr,rfl⟩,?_⟩
      rw [cache r hr, scan_tags]
      exact ⟨i,hi,hit⟩
    · exact ⟨lower i,.inl ⟨i,hi,rfl⟩,hit⟩

/-- The actual stream of fresh bounds and cached summaries can be
interleaved arbitrarily, including repeated hits of a shared summary. -/
theorem mixed_cover {xs : List Nat} {stream : List Lower}
    (cache : ∀ r ∈ roots, saved r = scan lower (visit g r))
    (cover : ∀ i, i ∈ roots.flatMap (visit g) ++ fresh ↔ i ∈ xs)
    (parts : ∀ x, x ∈ stream ↔ x ∈ fresh.map lower ∨ x ∈ roots.map saved) :
    stream.foldl Lower.join Lower.empty = scan lower xs := by
  rw [← reuse_cover cache cover, reuse]
  exact fold_congr fun x => (parts x).trans List.mem_append.symm

theorem receiver_bound (cache : ∀ r ∈ roots, saved r = scan lower (visit g r))
    (front : Frontier g s fresh roots) (ok : Bounded g) (inside : s < g.size) :
    reuse lower saved fresh roots = scan lower (visit g s) :=
  reuse_cover cache (front.cover ok inside)

theorem record_kind (cache : ∀ r ∈ roots, saved r = scan lower (visit g r))
    (front : Frontier g s fresh roots) (ok : Bounded g) (inside : s < g.size) :
    reuse lower saved fresh roots ≠ Lower.empty ↔
      ∃ i, Path g s i ∧ lower i ≠ Lower.empty := by
  simp only [receiver_bound cache front ok inside, scan_nonempty, (Region.correct ok inside).exact]

theorem record_kind_bool (cache : ∀ r ∈ roots, saved r = scan lower (visit g r))
    (front : Frontier g s fresh roots) (ok : Bounded g) (inside : s < g.size) :
    decide (reuse lower saved fresh roots ≠ Lower.empty) =
      (visit g s).any (fun i => decide (lower i ≠ Lower.empty)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, receiver_bound cache front ok inside, scan_nonempty]

end Yulang.UnifiedInference.ReceiverCone
