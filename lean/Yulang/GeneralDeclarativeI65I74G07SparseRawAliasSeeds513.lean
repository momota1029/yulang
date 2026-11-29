import Yulang.GeneralDeclarativeI65I74G07PrecontractedOriginalRawAndMixed513

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414 (allRawRows496 boundNames496 visibleVariablePairs496 initialBounds496
  rawAliasGraph496 projectedAliasGraph496 initialProjectedAliases496 alias_graph_is_contained496
  aliasNames496 bound_graph_is_contained496)
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)

def rawBoundClassWitnesses513 (s : Raw511) : Nat → Nat :=
  let read := (precontractedRawStrictBounds513 s).read
  directedClassRepresentative513 (boundNames496 s) read

def sparseOriginalRawAliasEdges513 (s : Raw511) : List (Nat × Nat) :=
  let strictly := precontractedRawStrictBounds513 s
  (boundNames496 s).eraseDups.map
    (fun a => (a,directedClassRepresentative513 (boundNames496 s) strictly.read a)) ++
    visibleVariablePairs496 (allRawRows496 s)

private theorem exact_raw_strict_graph513 (s : Raw511) :
    (precontractedRawStrictBounds513 s).read = run (boundNames496 s) (initialBounds496 s) :=
  (precontracted_raw_strict_directed_read_is_the_old_bound_read513 s).trans
    (materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512 _ _)

private theorem exact_raw_seed_definition513 (s : Raw511) (a b : Nat) :
    rawAliasSeedsFromStrictBounds513 s a b = true ↔
      ((precontractedRawStrictBounds513 s).read a b = true ∧
        (precontractedRawStrictBounds513 s).read b a = true) ∨
      (a,b) ∈ visibleVariablePairs496 (allRawRows496 s) ∨
      (b,a) ∈ visibleVariablePairs496 (allRawRows496 s) := by
  simp only [rawAliasSeedsFromStrictBounds513,exact_raw_strict_graph513,
    materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512,
    Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem]

private theorem src_alias_table_support_simps513 (s : Raw511) (a : Nat) :
    a ∈ rawAliasActualNames513 s ↔ a ∈ boundNames496 s ∨
      a ∈ (visibleVariablePairs496 (allRawRows496 s)).flatMap (fun e => [e.1,e.2]) := by
  simp [rawAliasActualNames513,aliasNames496]

theorem every_sparse_raw_seed_uses_only_real_raw_alias_names513 (s : Raw511) :
    ∀ e ∈ sparseOriginalRawAliasEdges513 s,
        e.1 ∈ rawAliasActualNames513 s ∧ e.2 ∈ rawAliasActualNames513 s := by
  rintro ⟨a,b⟩ hit
  rw [sparseOriginalRawAliasEdges513,List.mem_append] at hit
  rcases hit with witness|var
  · obtain ⟨n,inside,eq⟩ := List.mem_map.mp witness
    have ⟨sameA,sameB⟩ : n = a ∧ rawBoundClassWitnesses513 s n = b := by simpa only [Prod.mk.injEq,rawBoundClassWitnesses513] using eq
    subst a
    subst b
    have insideA := List.mem_eraseDups.mp inside
    refine ⟨(src_alias_table_support_simps513 s n).mpr (.inl insideA),?_⟩
    have reflBit : sameDirectedClass513 (precontractedRawStrictBounds513 s).read n n = true := by
      simp [sameDirectedClass513]
    unfold rawBoundClassWitnesses513 directedClassRepresentative513 chooseOriginalAliasRepresentative513
    cases found : (boundNames496 s).find? (sameDirectedClass513 (precontractedRawStrictBounds513 s).read n) with
    | none => exact False.elim (List.find?_eq_none.mp found n insideA reflBit)
    | some j => exact (src_alias_table_support_simps513 s j).mpr (.inl (List.mem_of_find?_eq_some found))
  · exact ⟨(src_alias_table_support_simps513 s a).mpr (.inr (List.mem_flatMap.mpr ⟨(a,b),var,by simp⟩)),
      (src_alias_table_support_simps513 s b).mpr (.inr (List.mem_flatMap.mpr ⟨(a,b),var,by simp⟩))⟩

private theorem sparse_raw_bound_witness_edge_present513 (s : Raw511) (a : Nat) (inside : a ∈ boundNames496 s) :
    (a,rawBoundClassWitnesses513 s a) ∈ sparseOriginalRawAliasEdges513 s :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a,List.mem_eraseDups.mpr inside,rfl⟩)

private theorem one_sparse_edge_is_old_raw_link513 (s : Raw511) {a b : Nat}
    (edge : (a,b) ∈ sparseOriginalRawAliasEdges513 s) :
    a = b ∨ rawAliasSeedsFromStrictBounds513 s a b = true := by
  rw [sparseOriginalRawAliasEdges513,List.mem_append] at edge
  rcases edge with witness|var
  · obtain ⟨n,_,eq⟩ := List.mem_map.mp witness
    have ⟨sameA,sameB⟩ : n = a ∧ rawBoundClassWitnesses513 s n = b := by simpa only [Prod.mk.injEq,rawBoundClassWitnesses513] using eq
    subst a
    subst b
    rcases (same_directed_class_is_equality_or_two_nonempty_walks513 ..).mp
      (a_directed_representative_really_belongs_to_the_same_component513 (boundNames496 s)
        (precontractedRawStrictBounds513 s).read n) with eq|twoWays
    · exact .inl eq
    · exact .inr ((exact_raw_seed_definition513 ..).mpr (.inl twoWays))
  · exact .inr ((exact_raw_seed_definition513 ..).mpr (.inr (.inl var)))

private theorem each_old_raw_seed_can_be_replaced_by_sparse_witnesses513 (s : Raw511) {a b : Nat}
    (edge : rawAliasSeedsFromStrictBounds513 s a b = true) :
    GeneratedAliasConnections513 (sparseOriginalRawAliasEdges513 s) a b := by
  rcases (exact_raw_seed_definition513 ..).mp edge with twoWays|direct|opposite
  · have forward := twoWays.1
    rw [exact_raw_strict_graph513] at forward
    have inside := finite_nonempty_directed_closure_retains_both_actual_endpoints513 _ _
      (bound_graph_is_contained496 s) a b forward
    have closed : DirectedTransitive513 (precontractedRawStrictBounds513 s).read := by
      rw [exact_raw_strict_graph513]
      exact finite_nonempty_directed_closure_is_transitive513 _ _ (bound_graph_is_contained496 s)
    have reps : rawBoundClassWitnesses513 s a = rawBoundClassWitnesses513 s b :=
      one_directed_class_has_an_identical_representative_for_every_member513 _ _ closed a b inside.1
        ((same_directed_class_is_equality_or_two_nonempty_walks513 ..).mpr (.inr twoWays))
    exact .trans (.forward (sparse_raw_bound_witness_edge_present513 s a inside.1))
      (reps.symm ▸ .backward (sparse_raw_bound_witness_edge_present513 s b inside.2))
  · exact .forward (List.mem_append_right _ direct)
  · exact .backward (List.mem_append_right _ opposite)

theorem sparse_raw_seed_components_are_the_original_reflexive_raw_alias_walks513
    (s : Raw511) (a b : Nat) :
    GeneratedAliasConnections513 (sparseOriginalRawAliasEdges513 s) a b ↔
      a = b ∨ Walk (rawAliasSeedsFromStrictBounds513 s) a b := by
  constructor
  · intro connected
    induction connected with
    | refl n => exact .inl rfl
    | forward yes =>
      exact (one_sparse_edge_is_old_raw_link513 s yes).imp_right Walk.step
    | backward yes =>
      exact (one_sparse_edge_is_old_raw_link513 s yes).imp Eq.symm
        (fun h => .step ((original_raw_alias_seed_graph_is_symmetric513 ..).trans h))
    | trans _ _ first last =>
      rcases first with equal|p
      · exact equal ▸ last
      rcases last with equal|q
      · exact equal ▸ .inr p
      · exact .inr (.along p q)
  · rintro (rfl|chain)
    · exact .refl _
    induction chain with
    | step present => exact each_old_raw_seed_can_be_replaced_by_sparse_witnesses513 s present
    | along _ _ first last => exact .trans first last

def sparseOriginalRawAliasTable513 (s : Raw511) : RawAliasRepresentativeTable513 :=
  collectAliasClassesFromEdges513 (rawAliasActualNames513 s) (sparseOriginalRawAliasEdges513 s)

theorem merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact513 (s : Raw511) :
    rawAliasRepresentativeBit513 (sparseOriginalRawAliasTable513 s) = rawAliasGraph496 s := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [rawAliasRepresentativeBit513,beq_iff_eq,sparseOriginalRawAliasTable513,
    class_labels_read_exactly_the_equivalence_generated_by_all_processed_literal_edges513
      _ _ (every_sparse_raw_seed_uses_only_real_raw_alias_names513 s),
    sparse_raw_seed_components_are_the_original_reflexive_raw_alias_walks513]
  simp only [rawAliasGraph496,projectedAliasGraph496,Bool.or_eq_true,decide_eq_true_eq,
    run_exact (alias_graph_is_contained496 s (allRawRows496 s)),
    strict_raw_alias_generators_are_exactly_the_unmodified_original_generators513]

theorem sparse_raw_seed_list_uses_one_per_distinct_bound_name_plus_written_aliases513 (s : Raw511) :
    (sparseOriginalRawAliasEdges513 s).length = (boundNames496 s).eraseDups.length +
      (visibleVariablePairs496 (allRawRows496 s)).length := by
  simp [sparseOriginalRawAliasEdges513]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
