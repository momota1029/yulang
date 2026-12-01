import Yulang.GeneralDeclarativeI65I74G07DirectedClassC415Packet513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)

def renameDirectedSeeds513 (f : Nat → Nat) (old : List (Nat × Nat)) : List (Nat × Nat) :=
  old.map fun edge => (f edge.1, f edge.2)

theorem a_renamed_directed_edge_is_backed_by_an_actual_original_edge513
    (f : Nat → Nat) (old : List (Nat × Nat)) (a b : Nat) :
    lookup (renameDirectedSeeds513 f old) a b = true ↔
      ∃ x y, f x = a ∧ f y = b ∧ lookup old x y = true := by
  unfold lookup
  simp only [renameDirectedSeeds513,List.contains_iff_mem,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,y⟩,inside,first,last⟩
    exact ⟨x,y,first,last,inside⟩
  · rintro ⟨x,y,first,last,inside⟩
    exact ⟨(x,y),inside,first,last⟩

def WalkSoundClasses513 (f : Nat → Nat) (g : Graph) : Prop :=
  ∀ a b, f a = f b → a = b ∨ Walk g a b

theorem each_original_nonempty_walk_projects_to_a_nonempty_quotient_walk513
    (f : Nat → Nat) (old : List (Nat × Nat)) {a b : Nat} (path : Walk (lookup old) a b) :
    Walk (lookup (renameDirectedSeeds513 f old)) (f a) (f b) := by
  induction path with
  | step hit =>
    exact .step ((a_renamed_directed_edge_is_backed_by_an_actual_original_edge513 ..).mpr
      ⟨_,_,rfl,rfl,hit⟩)
  | along _ _ first last => exact .along first last

theorem each_nonempty_quotient_walk_lifts_to_a_nonempty_original_walk513
    (f : Nat → Nat) (old : List (Nat × Nat)) (safe : WalkSoundClasses513 f (lookup old))
    {a b : Nat} (path : Walk (lookup (renameDirectedSeeds513 f old)) a b) :
    ∃ x y, f x = a ∧ f y = b ∧ Walk (lookup old) x y := by
  induction path with
  | step hit =>
    obtain ⟨x,y,first,last,actual⟩ :=
      (a_renamed_directed_edge_is_backed_by_an_actual_original_edge513 ..).mp hit
    exact ⟨x,y,first,last,.step actual⟩
  | along _ _ first last =>
    obtain ⟨x,m,sameX,sameM,p⟩ := first
    obtain ⟨n,y,sameN,sameY,q⟩ := last
    refine ⟨x,y,sameX,sameY,?_⟩
    rcases safe m n (sameM.trans sameN.symm) with eq|bridge
    · subst n
      exact .along p q
    · exact .along p (.along bridge q)

theorem reading_a_quotient_at_the_labelled_endpoints_is_strictly_exact513
    (f : Nat → Nat) (old : List (Nat × Nat)) (safe : WalkSoundClasses513 f (lookup old)) (a b : Nat) :
    Walk (lookup (renameDirectedSeeds513 f old)) (f a) (f b) ↔ Walk (lookup old) a b := by
  constructor
  · intro path
    obtain ⟨x,y,sameA,sameB,p⟩ := each_nonempty_quotient_walk_lifts_to_a_nonempty_original_walk513 f old safe path
    have fromA : Walk (lookup old) a y := by
      rcases safe a x sameA.symm with eq|lead
      · subst x
        exact p
      · exact .along lead p
    rcases safe y b sameB with eq|tail
    · subst y
      exact fromA
    · exact .along fromA tail
  · exact each_original_nonempty_walk_projects_to_a_nonempty_quotient_walk513 f old

theorem quotient_directed_seed_edges_stay_in_the_mapped_finite_support513
    (pool : List Nat) (f : Nat → Nat) (old : List (Nat × Nat)) (supported : Contained (lookup old) pool) :
    Contained (lookup (renameDirectedSeeds513 f old)) ((pool.map f).eraseDups) := by
  intro a b yes
  obtain ⟨x,y,first,last,edge⟩ :=
    (a_renamed_directed_edge_is_backed_by_an_actual_original_edge513 ..).mp yes
  obtain ⟨insideX,insideY⟩ := supported x y edge
  exact ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,insideX,first⟩),
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨y,insideY,last⟩)⟩

theorem closing_only_the_quotient_preserves_the_original_strict_closure_for_every_pair513
    (pool : List Nat) (f : Nat → Nat) (old : List (Nat × Nat)) (supported : Contained (lookup old) pool)
    (safe : WalkSoundClasses513 f (lookup old)) :
    (fun a b => run ((pool.map f).eraseDups) (lookup (renameDirectedSeeds513 f old)) (f a) (f b)) =
      run pool (lookup old) := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [run_exact (quotient_directed_seed_edges_stay_in_the_mapped_finite_support513 _ _ _ supported),
    run_exact supported]
  exact reading_a_quotient_at_the_labelled_endpoints_is_strictly_exact513 f old safe a b

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
