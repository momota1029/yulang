import Yulang.GeneralDeclarativeI65I74G07VerifiedDagRankC415Packet515

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
open Checker408 (Problem)
open GeneralDeclarativeHead320 (Models)
open OpenTail414.FiniteClosure496 (lookup run)

def typedIsolatedArrows515 (n : Nat) : List (Nat × Nat) :=
  (1,100) :: (List.range n).map fun i => (1000+2*i,1001+2*i)

def typedReconvergingDiamonds515 (n : Nat) : List (Nat × Nat) :=
  (1,100) :: (List.range n).flatMap fun i =>
    let k := 100+3*i
    [(k,k+1),(k,k+2),(k+1,k+3),(k+2,k+3)]

theorem every_isolated_arrow_extension_has_an_ordinary_int_model515 (n : Nat) :
    Models (typedDirectedOrdinary514 (typedIsolatedArrows515 n)) connectedTypedAssignment513 := by
  apply every_admissible_typed_directed_fixture_has_an_ordinary_model514
  intro edge h
  rcases List.mem_cons.mp h with rfl | later
  · exact ⟨Or.inl rfl,Or.inr (by decide)⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp later
    exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

theorem every_reconverging_diamond_extension_has_an_ordinary_int_model515 (n : Nat) :
    Models (typedDirectedOrdinary514 (typedReconvergingDiamonds515 n)) connectedTypedAssignment513 := by
  apply every_admissible_typed_directed_fixture_has_an_ordinary_model514
  intro edge h
  rcases List.mem_cons.mp h with rfl | later
  · exact ⟨Or.inl rfl,Or.inr (by decide)⟩
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp later
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

def authoredIsolatedArrowsC415515 (n : Nat) : Option Problem :=
  build [parent,child] (typedDirectedOrdinary514 (typedIsolatedArrows515 n))

def authoredReconvergingDiamondsC415515 (n : Nat) : Option Problem :=
  build [parent,child] (typedDirectedOrdinary514 (typedReconvergingDiamonds515 n))

def replayOriginalWhereSignature515 (p : Option Problem) : Option (Nat × List (List Nat) × Nat × Nat) :=
  p.bind fun q => ((computeVerifiedDagRankC415Packet515 q).bind (replaySparseC415Direct511 q)).map fun v =>
    (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
      v.parent.candidate.ordinal,v.child.candidate.ordinal)

theorem isolated_arrows_keep_the_independent_where_occurrence_and_ordinals515 :
    replayOriginalWhereSignature515 (authoredIsolatedArrowsC415515 3) = some (3,[[61,0]],0,1) := by
  unfold replayOriginalWhereSignature515
  simp only [verified_DAG_rank_keeps_every_wire_and_rejection515]
  decide +kernel

theorem reconverging_diamonds_keep_the_independent_where_occurrence_and_ordinals515 :
    replayOriginalWhereSignature515 (authoredReconvergingDiamondsC415515 2) = some (3,[[61,0]],0,1) := by
  unfold replayOriginalWhereSignature515
  simp only [verified_DAG_rank_keeps_every_wire_and_rejection515]
  decide +kernel

theorem the_checked_DAG_pipeline_keeps_two_where_outside_its_specialized_scope515 :
    authoredTwoWhereC415Control513.isSome = true ∧
      (authoredTwoWhereC415Control513.bind computeVerifiedDagRankC415Packet515).isSome = false := by
  decide +kernel

theorem the_checked_DAG_pipeline_preserves_raw_structural_and_duplicate_split_rejection515 :
    ((build [parent,child] {ordinary with equations := ordinary.equations ++ [⟨0,.variant 33 (.variable 0)⟩]}).bind
      computeVerifiedDagRankC415Packet515).isSome = false ∧
    ((build [parent,child] {ordinary with equations := ordinary.equations ++ [splitRow]}).bind
      computeVerifiedDagRankC415Packet515).isSome = false := by decide +kernel

theorem the_verified_candidate_matches_the_earlier_dual_guarded_canonical_C415_entry515 (p : Problem) :
    computeVerifiedDagRankC415Packet515 p = computeDualMaterializedC415Packet512 p := by
  rw [verified_DAG_rank_keeps_every_wire_and_rejection515,
    indexed_visited_and_reached_only_preserve_all_wires_and_rejections514,
    indexed_shape_owners_preserve_all_complete_C415_packets_and_every_rejection514,
    the_no_global_reach_cache_producer_keeps_every_packet_and_rejection514,
    the_indexed_C415_candidate_keeps_every_entire_guarded_packet_and_rejection514,
    strict_structural_worklists_keep_every_exact_guarded_C415_packet514,
    the_full_scc_cached_C415_producer_keeps_every_dual_materialized_result514]

theorem the_real_typed_regular_raw_cycle_still_triggers_the_original_guard515 :
    let s := rawRegularCycleWithActualModel514
    let repr := checkedRawAliasTable515 s
    let label := indexedAliasAddressLookup514 (indexStableNatAssociation514 repr.addresses)
    rawSiteWithFastVisited514 s label (shapeOwnerAdjacency514 s label) 0 = true := by
  simp only [checked_raw_alias_table_is_still_the_same_ordered_original_table515]
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
