import Yulang.OutputShare

/-! Across successive requests to one immutable graph, visiting only
missing predecessors has the edge charge of a single multi-root traversal.
Requests need not be known in advance. -/
namespace Yulang.UnifiedInference.ConeWork

open SccProjection
open SccProjection.Region (From)
open AssociatedBounds.OutputShare (Frontier)

/-- The list of requests is in reverse arrival order. One charge per
request and per inspected adjacency entry, including parallel edges.
An already answered request is allowed to have an empty fresh list. -/
inductive Run (g : Graph) : List Nat → List Nat → Nat → Prop where
  | empty : Run g [] [] 0
  | query {xs seen cost s fresh exits} :
    Run g xs seen cost →
    Frontier g s fresh exits →
    exits ⊆ seen →
    (fresh ++ seen).Nodup →
    Run g (s :: xs) (fresh ++ seen) (cost + 1 + (fresh.flatMap (next g)).length)

variable {g : Graph} {xs seen : List Nat} {cost : Nat}

theorem Run.invariant (run : Run g xs seen cost) :
    seen.Nodup ∧ (∀ i, i ∈ seen ↔ From g xs i) ∧
      cost = xs.length + (seen.flatMap (next g)).length := by
  induction run with
  | empty => simp [From]
  | @query xs seen cost s fresh exits _ front saved once ih =>
    refine ⟨once, ?_, ?_⟩
    · intro i
      constructor
      · intro mem
        rcases List.mem_append.mp mem with localHit | old
        · exact ⟨s, .head _, front.localPath i localHit⟩
        · obtain ⟨r, hr, path⟩ := (ih.2.1 i).mp old
          exact ⟨r, .tail _ hr, path⟩
      · rintro ⟨r, hr, path⟩
        rcases List.mem_cons.mp hr with rfl | earlier
        · have add (j) (hit : j ∈ fresh ∨ j ∈ exits) : j ∈ fresh ++ seen :=
            List.mem_append.mpr (hit.imp_right (fun h => saved h))
          induction path with
          | start => exact add _ front.seed
          | @step j k _ edge prev =>
            rcases List.mem_append.mp prev with new | old
            · exact add _ (front.closed j new k edge)
            · obtain ⟨p, hp, reach⟩ := (ih.2.1 j).mp old
              exact List.mem_append_right _ ((ih.2.1 k).mpr ⟨p, hp, .step reach edge⟩)
        · exact List.mem_append_right _ ((ih.2.1 i).mpr ⟨r, earlier, path⟩)
    · rw [ih.2.2, List.length_cons, List.flatMap_append, List.length_append]
      omega

theorem Run.single_traversal (run : Run g xs seen cost) (ok : Bounded g)
    (valid : Region.Starts g xs) :
    cost = Region.charges g xs ∧ cost ≤ xs.length + Local.arcCount g := by
  obtain ⟨once, exactVisit, work⟩ := run.invariant
  have all := Region.coverage ok valid
  have perm := (List.perm_ext_iff_of_nodup once all.once).mpr
    (fun i => (exactVisit i).trans (all.exact i).symm)
  have equal : cost = Region.charges g xs := by
    rw [work, all.count, (List.Perm.flatMap_right (next g) perm).length_eq]
  exact ⟨equal, equal ▸ Region.charges_bound ok valid⟩

/-- The same boundary of completed neighbors suffices at each member
of a mutually reachable group. -/
theorem component {group exits : List Nat}
    (mutualPath : ∀ i ∈ group, ∀ j ∈ group, Path g i j)
    (external : ∀ j ∈ exits, ∃ i ∈ group, j ∈ next g i)
    (closed : ∀ i ∈ group, ∀ j ∈ next g i, j ∈ group ∨ j ∈ exits)
    (s : Nat) (hs : s ∈ group) : Frontier g s group exits := by
  refine ⟨.inl hs, mutualPath s hs, ?_, closed⟩
  intro j hj
  obtain ⟨i, hi, edge⟩ := external j hj
  exact .step (mutualPath s hs i hi) edge

end Yulang.UnifiedInference.ConeWork
