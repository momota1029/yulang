import Yulang.GeneralDeclarativeI65I74G07FoldAliasClasses513

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open OpenTail414 (allRawRows496 aliasNames496 initialBounds496 boundNames496
  initialProjectedAliases496 visibleVariablePairs496 rawAliasGraph496 projectedAliasGraph496
  alias_graph_is_contained496)
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup tabulate product
  mem_product lookup_tabulate run_exact)

def rawAliasSeedsFromStrictBounds513 (s : Raw511) : Graph :=
  let d := materializeClosedPairs512 (boundNames496 s) (initialBounds496 s)
  let vars := visibleVariablePairs496 (allRawRows496 s)
  fun a b => (lookup d a b && lookup d b a) ||
    (vars.contains (a,b) || vars.contains (b,a))

theorem strict_raw_alias_generators_are_exactly_the_unmodified_original_generators513 (s : Raw511) :
    rawAliasSeedsFromStrictBounds513 s = initialProjectedAliases496 s (allRawRows496 s) := rfl

theorem original_raw_alias_seed_graph_is_symmetric513 (s : Raw511) (a b : Nat) :
    rawAliasSeedsFromStrictBounds513 s a b = rawAliasSeedsFromStrictBounds513 s b a := by
  simp [rawAliasSeedsFromStrictBounds513,Bool.and_comm,Bool.or_comm]

theorem every_original_raw_alias_seed_has_both_names_in_the_actual_pool513 (s : Raw511) :
    Contained (rawAliasSeedsFromStrictBounds513 s) (rawAliasActualNames513 s) := by
  intro a b existsEdge
  rw [strict_raw_alias_generators_are_exactly_the_unmodified_original_generators513] at existsEdge
  obtain ⟨first,last⟩ := alias_graph_is_contained496 s (allRawRows496 s) a b existsEdge
  exact ⟨List.mem_eraseDups.mpr first,List.mem_eraseDups.mpr last⟩

def incrementalOriginalRawAliasTable513 (s : Raw511) : RawAliasRepresentativeTable513 :=
  let pool := rawAliasActualNames513 s
  let seed := rawAliasSeedsFromStrictBounds513 s
  scanAliasGeneratorGrid513 pool pool seed (identityRawAliasTable513 pool)

private def referenceAliasEdgeRows513 (s : Raw511) : List (Nat × Nat) :=
  tabulate (rawAliasActualNames513 s) (rawAliasSeedsFromStrictBounds513 s)

private theorem membership_in_reference_alias_rows_is_exact_seed_truth513 (s : Raw511) (a b : Nat) :
    (a,b) ∈ referenceAliasEdgeRows513 s ↔ rawAliasSeedsFromStrictBounds513 s a b = true := by
  have coverage := every_original_raw_alias_seed_has_both_names_in_the_actual_pool513 s
  change _ ∈ _ ↔ _
  unfold referenceAliasEdgeRows513
  rw [← List.contains_iff_mem,← lookup,lookup_tabulate]
  exact ⟨fun h => h.2.2,fun h => ⟨(coverage a b h).1,(coverage a b h).2,h⟩⟩

private theorem reference_alias_rows_connect_exactly_the_reflexive_seed_walk513
    (s : Raw511) (a b : Nat) :
    GeneratedAliasConnections513 (referenceAliasEdgeRows513 s) a b ↔
      a = b ∨ Walk (rawAliasSeedsFromStrictBounds513 s) a b := by
  constructor
  · intro rel
    induction rel with
    | refl k => exact .inl rfl
    | forward edge =>
      exact .inr (.step ((membership_in_reference_alias_rows_is_exact_seed_truth513 ..).mp edge))
    | backward edge =>
      exact .inr (.step ((original_raw_alias_seed_graph_is_symmetric513 ..).trans
        ((membership_in_reference_alias_rows_is_exact_seed_truth513 ..).mp edge)))
    | trans _ _ before after =>
      rcases before with rfl|h
      · exact after
      rcases after with rfl|k
      · exact .inr h
      · exact .inr (.along h k)
  · rintro (rfl|walk)
    · exact .refl _
    · induction walk with
      | step yes => exact .forward ((membership_in_reference_alias_rows_is_exact_seed_truth513 ..).mpr yes)
      | along _ _ first last => exact .trans first last

private theorem old_raw_alias_graph_means_reflexive_walk_of_original_seed_edges513
    (s : Raw511) (a b : Nat) :
    rawAliasGraph496 s a b = true ↔ a = b ∨ Walk (rawAliasSeedsFromStrictBounds513 s) a b := by
  simp only [rawAliasGraph496,projectedAliasGraph496,Bool.or_eq_true,decide_eq_true_eq,
    run_exact (alias_graph_is_contained496 s (allRawRows496 s)),
    strict_raw_alias_generators_are_exactly_the_unmodified_original_generators513]

theorem incremental_pair_free_raw_alias_closure_reads_the_exact_original_rule513 (s : Raw511) :
    rawAliasRepresentativeBit513 (incrementalOriginalRawAliasTable513 s) = rawAliasGraph496 s := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  have domains : ∀ e ∈ referenceAliasEdgeRows513 s, e.1 ∈ rawAliasActualNames513 s ∧ e.2 ∈ rawAliasActualNames513 s := by
    rintro ⟨x,y⟩ hit
    exact every_original_raw_alias_seed_has_both_names_in_the_actual_pool513 s x y
      ((membership_in_reference_alias_rows_is_exact_seed_truth513 s x y).mp hit)
  have exactTable : incrementalOriginalRawAliasTable513 s =
      collectAliasClassesFromEdges513 (rawAliasActualNames513 s) (referenceAliasEdgeRows513 s) :=
    scanning_on_demand_has_exactly_the_same_result_as_folding_the_finite_edge_table513 ..
  rw [rawAliasRepresentativeBit513,beq_iff_eq,exactTable]
  exact (class_labels_read_exactly_the_equivalence_generated_by_all_processed_literal_edges513 _ _ domains a b).trans
    ((reference_alias_rows_connect_exactly_the_reflexive_seed_walk513 s a b).trans
      (old_raw_alias_graph_means_reflexive_walk_of_original_seed_edges513 s a b).symm)

theorem incremental_raw_alias_closure_stores_one_pair_per_actual_name_without_a_closure_pair_table513
    (s : Raw511) :
    (incrementalOriginalRawAliasTable513 s).addresses.length = (rawAliasActualNames513 s).length := by
  have exactTable : incrementalOriginalRawAliasTable513 s =
      collectAliasClassesFromEdges513 (rawAliasActualNames513 s) (referenceAliasEdgeRows513 s) :=
    scanning_on_demand_has_exactly_the_same_result_as_folding_the_finite_edge_table513 ..
  rw [exactTable,the_incremental_alias_result_has_one_row_per_retained_name513]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
