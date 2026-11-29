import Yulang.GeneralDeclarativeI65I74G07ExactClassPartition514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)

def reversedStrictSeed514 (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  edges.map Prod.swap

theorem reading_the_reverse_seed_relation_reverses_exactly_each_written_edge514
    (edges : List (Nat × Nat)) (a b : Nat) :
    lookup (reversedStrictSeed514 edges) a b = true ↔ lookup edges b a = true := by
  simp only [reversedStrictSeed514, lookup,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,inside,eq⟩
    cases eq
    exact inside
  · intro inside
    exact ⟨(b,a),inside,rfl⟩

theorem reversing_real_edges_reverses_exactly_original_nonempty_walks514
    (edges : List (Nat × Nat)) (a b : Nat) :
    Walk (lookup (reversedStrictSeed514 edges)) a b ↔ Walk (lookup edges) b a := by
  constructor
  · intro p
    induction p with
    | step e => exact .step ((reading_the_reverse_seed_relation_reverses_exactly_each_written_edge514 ..).mp e)
    | along _ _ first last => exact .along last first
  · intro p
    induction p with
    | step e => exact .step ((reading_the_reverse_seed_relation_reverses_exactly_each_written_edge514 ..).mpr e)
    | along _ _ first last => exact .along last first

theorem the_reverse_literal_seed_uses_the_same_actual_name_pool514
    (edges : List (Nat × Nat)) (pool : List Nat) (support : Contained (lookup edges) pool) :
    Contained (lookup (reversedStrictSeed514 edges)) pool := by
  intro a b e
  exact (support b a ((reading_the_reverse_seed_relation_reverses_exactly_each_written_edge514 ..).mp e)).symm

structure SCCRow514 where
  pivot : Nat
  fw : List (Option Nat)
  bw : List (Option Nat)

def SCCRow514.bit (r : SCCRow514) (n : Nat) := (r.pivot == n) ||
  (r.fw.contains (some n) && r.bw.contains (some n))

def worklistSCCRow514 (capacity : Nat) (forward backward : DirectedAdjacencyIndex514) (pivot : Nat) : SCCRow514 :=
  ⟨pivot,indexedStrictWorklist514 capacity forward pivot,indexedStrictWorklist514 capacity backward pivot⟩

theorem two_indexed_worklists_test_the_exact_original_strong_component514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (a b : Nat) :
    (worklistSCCRow514 pool.eraseDups.length (collectLiteralNeighbors514 edges)
      (collectLiteralNeighbors514 (reversedStrictSeed514 edges)) a).bit b =
      sameDirectedClass513 (run pool (lookup edges)) a b := by
  have fw := congrFun (congrFun (indexed_worklist_preserves_every_strict_original_directed_query514 pool edges support) a) b
  have bw := congrFun (congrFun (indexed_worklist_preserves_every_strict_original_directed_query514 pool
    (reversedStrictSeed514 edges) (the_reverse_literal_seed_uses_the_same_actual_name_pool514 edges pool support)) a) b
  have reverseBit : run pool (lookup (reversedStrictSeed514 edges)) a b = run pool (lookup edges) b a := by
    apply Bool.eq_iff_iff.mpr
    rw [run_exact (the_reverse_literal_seed_uses_the_same_actual_name_pool514 edges pool support),
      run_exact support]
    exact reversing_real_edges_reverses_exactly_original_nonempty_walks514 edges a b
  change ((a == b) || (indexedDirectedWalks514 pool edges a b &&
    indexedDirectedWalks514 pool (reversedStrictSeed514 edges) a b)) = _
  rw [fw,bw,reverseBit]
  rfl

theorem strongly_connected_classes_of_the_strict_closure_are_an_equivalence514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) :
    IsFiniteClassRelation514 (sameDirectedClass513 (run pool (lookup edges))) := by
  let g := run pool (lookup edges)
  have transG := finite_nonempty_directed_closure_is_transitive513 pool (lookup edges) support
  have mem (a b : Nat) : sameDirectedClass513 g a b = true ↔ a = b ∨ (g a b = true ∧ g b a = true) :=
    same_directed_class_is_equality_or_two_nonempty_walks513 g a b
  refine ⟨fun a => (mem a a).mpr (.inl rfl), ?_, ?_⟩
  · intro a b
    apply Bool.eq_iff_iff.mpr
    rw [mem,mem]
    exact ⟨fun h => h.elim (fun e => .inl e.symm) (fun p => .inr p.symm),
      fun h => h.elim (fun e => .inl e.symm) (fun p => .inr p.symm)⟩
  · intro a b c h k
    rcases (mem a b).mp h with rfl|first
    · exact k
    rcases (mem b c).mp k with rfl|last
    · exact h
    exact (mem a c).mpr (.inr ⟨transG a b c first.1 last.1, transG c b a last.2 first.2⟩)

def fullSCCRepresentativeTable514 (pool : List Nat) (edges : List (Nat × Nat)) : RawAliasRepresentativeTable513 :=
  let names := pool.eraseDups
  let forward := collectLiteralNeighbors514 edges
  let backward := collectLiteralNeighbors514 (reversedStrictSeed514 edges)
  ⟨bucketRepresentatives514 (worklistSCCRow514 names.length forward backward) SCCRow514.bit names.length names⟩

theorem full_SCC_labels_read_back_the_first_actual_member_or_the_original_inactive_name514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (q : Nat) :
    (fullSCCRepresentativeTable514 pool edges).lookup q = if q ∈ pool then
      ((pool.eraseDups.find? fun p => sameDirectedClass513 (run pool (lookup edges)) p q)).getD q
      else q := by
  unfold RawAliasRepresentativeTable513.lookup
  dsimp only [fullSCCRepresentativeTable514]
  rw [bucketed_first_representative_agrees_with_original_first_member514 _ _
    (sameDirectedClass513 (run pool (lookup edges)))
    (strongly_connected_classes_of_the_strict_closure_are_an_equivalence514 pool edges support)
    (two_indexed_worklists_test_the_exact_original_strong_component514 pool edges support)
    _ _ (Nat.le_refl _) q]
  by_cases inside : q ∈ pool <;> simp [inside]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
