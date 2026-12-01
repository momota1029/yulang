import Yulang.GeneralDeclarativeI65I74G07PackedDagRankSummary515

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414.FiniteClosure496 (Contained lookup)

/-- No extra edges are guessed. Only the topological order is a candidate. -/
def summarizePacketRanksViaVerifiedDag515 (d : ReverseSccAdjacency514) (edges : List (Nat × Nat))
    (base sites : List Nat) : RankWordIndex515 :=
  let names := base ++ sites
  let byLabel := rankContributionIndex515 d.label names
  let byName := rankContributionIndex515 id names
  match checkedDAGWords515 d.quotientKeys edges (fun a => byLabel.getD a 0) with
  | none => summarizeAllPacketRanks515 d base sites
  | some table =>
    let incoming := incomingRowsFromEdges515 edges
    let row := fun n => table.getD n 0
    indexStableNatAssociation514 ((names.map d.label).eraseDups.map fun target =>
      let word := byName.getD target 0 ||| wordUnionOfRows515 row (incoming (d.label target))
      (target,summarizeFromPackedRankWord515 base sites word))

theorem verified_DAG_or_worklist_produces_the_same_exact_rank_summary515
    (d : ReverseSccAdjacency514) (edges : List (Nat × Nat))
    (support : Contained (lookup edges) d.quotientKeys)
    (same : d.backward = collectLiteralNeighbors514 (reversedStrictSeed514 edges))
    (base sites : List Nat) :
    summarizePacketRanksViaVerifiedDag515 d edges base sites = summarizeAllPacketRanks515 d base sites := by
  unfold summarizePacketRanksViaVerifiedDag515 summarizeAllPacketRanks515
  dsimp only
  split
  next => rfl
  next tab checked =>
    apply congrArg indexStableNatAssociation514
    apply List.map_congr_left
    intro target _
    congr 1
    change summarizeFromPackedRankWord515 base sites
      ((rankContributionIndex515 id (base ++ sites)).getD target 0 |||
        strictWordFromLastActualEdges515 edges tab (d.label target)) = _
    rw [one_packed_word_from_a_verified_quotient_table_matches_every_old_rank_bit515
      d edges _ support same tab checked target,
      packing_and_unpacking_base_and_named_site_bits_preserves_the_entire_summary515]
    rfl

def mixedIndexedQuotientEdges515 (actual : Raw511) : List (Nat × Nat) :=
  renameDirectedSeeds513 (indexedHistoricalReverseAdjacency515 actual).label (mixedBoundEdges512 actual)

theorem verified_DAG_keeps_every_actual_mixed_rank_word515 (actual : Raw511) (base sites : List Nat) :
    let d := indexedHistoricalReverseAdjacency515 actual
    summarizePacketRanksViaVerifiedDag515 d (mixedIndexedQuotientEdges515 actual) base sites =
      summarizeAllPacketRanks515 d base sites := by
  apply verified_DAG_or_worklist_produces_the_same_exact_rank_summary515
  · exact quotient_directed_seed_edges_stay_in_the_mapped_finite_support513
      (mixedBoundPool512 actual) (indexedHistoricalReverseAdjacency515 actual).label _ 
      (every_original_mixed_bound_edge_stays_within_its_computed_pool512 actual)
  · rfl

def prepareDagRankAt515 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 :=
  let actual := trimmableGraphRelationships512 p.state.core.current.ordinary
  prepareGuardedSharedAt515 indexedHistoricalReverseAdjacency515
    (fun d base sites => summarizePacketRanksViaVerifiedDag515 d
      (renameDirectedSeeds513 d.label (mixedBoundEdges512 actual)) base sites) p v

theorem verified_DAG_rank_keeps_every_prepared_original_packet515
    (p : Problem) (v : VerifiedClosed p) :
    prepareDagRankAt515 p v = prepareGuardedSharedAt515 indexedHistoricalReverseAdjacency515 summarizeAllPacketRanks515 p v := by
  let actual := trimmableGraphRelationships512 p.state.core.current.ordinary
  have exactSummary (base sites : List Nat) :
      summarizePacketRanksViaVerifiedDag515 (indexedHistoricalReverseAdjacency515 actual)
        (renameDirectedSeeds513 (indexedHistoricalReverseAdjacency515 actual).label (mixedBoundEdges512 actual))
        base sites = summarizeAllPacketRanks515 (indexedHistoricalReverseAdjacency515 actual) base sites :=
    verified_DAG_keeps_every_actual_mixed_rank_word515 actual base sites
  dsimp only [actual] at exactSummary
  simp only [prepareDagRankAt515,prepareGuardedSharedAt515,exactSummary]

def computeVerifiedDagRankC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverWithIndexedPivots515 p).bind (prepareDagRankAt515 p)

theorem verified_DAG_rank_keeps_every_wire_and_rejection515 (p : Problem) :
    computeVerifiedDagRankC415Packet515 p = computeFastIndexedVisitsC415Packet514 p := by
  rw [← fully_indexed_shared_words_keep_every_complete_wire_and_rejection515,
    ← guard_first_preserves_the_entire_accepted_or_rejected_packet515]
  have prep := funext (verified_DAG_rank_keeps_every_prepared_original_packet515 p)
  simp only [computeVerifiedDagRankC415Packet515,computeGuardedSharedC415Packet515,prep]

theorem every_verified_DAG_rank_wire_replays_to_the_same_independent_source_and_where515
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeVerifiedDagRankC415Packet515 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_final_visited_index_emission_replays_to_the_same_original_where514
  rw [← verified_DAG_rank_keeps_every_wire_and_rejection515]
  exact made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
