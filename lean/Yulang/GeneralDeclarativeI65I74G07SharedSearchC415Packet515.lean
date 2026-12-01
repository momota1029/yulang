import Yulang.GeneralDeclarativeI65I74G07PacketSharedPredecessors515

set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def deriveWithPacketPredecessors515 (original snapshot : Raw511) (data : ReverseSccAdjacency514)
    (adj : DirectedAdjacencyIndex514) (cache : StrictPredecessorIndex515)
    (anchor site : Nat) : Option SparseOldEscape511 :=
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 snapshot anchor
  let seen := fastStrictCallback514 pool (rootIndexedShapeChildren514 adj data.label) site
  let reaches := fun n => reachedAnyLiteral514 seen (fun last => alias last n)
  if reaches site then none
  else
    let names := originalNamesInHistoricalOrder512 original site
    let scores := cacheHistoricalRankValuesByClass514 names data.label
      (exactRankMaskWithSharedSearch515 data cache names)
    let side := fun n => if alias site n then 0 else if reaches n then 1 else 2
    some (sparseHistoricalCandidateFromScoredRows514 scores side)

theorem shared_search_preserves_the_full_original_escape_in_every_site515
    (original snapshot : Raw511) (data : ReverseSccAdjacency514) (adj : DirectedAdjacencyIndex514)
    (sourceNames : List Nat) (anchor site : Nat) :
    deriveWithPacketPredecessors515 original snapshot data adj
      (sharedStrictPredecessorRows515 data sourceNames) anchor site =
    deriveOnlyActualReachedShape514 original snapshot data adj anchor site := by
  have rankExact (names : List Nat) :
      exactRankMaskWithSharedSearch515 data (sharedStrictPredecessorRows515 data sourceNames) names =
      fastOneClassRankMask514 names data :=
    funext (sharing_class_searches_preserves_every_mask_in_every_site_order515 data sourceNames names)
  simp only [deriveWithPacketPredecessors515,deriveOnlyActualReachedShape514,rankExact]

def prepareSharedSearchAt515 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := historicalReverseAdjacency514 actual
  let adj := shapeOwnerAdjacency514 actual table.label
  let cache := sharedStrictPredecessorRows515 table
    (([v.rows.root,v.rows.intSlot,v.rows.residual,v.rows.strSlot]).flatMap (originalNamesInHistoricalOrder512 s))
  let rank := deriveWithPacketPredecessors515 s actual table adj cache v.rows.root
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

theorem a_single_common_search_index_keeps_every_verified_preparation515 (p : Problem) (v : VerifiedClosed p) :
    prepareSharedSearchAt515 p v = prepareFastIndexedVisitsAt514 p v := by
  simp only [prepareSharedSearchAt515,prepareFastIndexedVisitsAt514,
    shared_search_preserves_the_full_original_escape_in_every_site515]

def computeSharedSearchC415Packet515 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithFastIndexedVisits514 p).bind (prepareSharedSearchAt515 p)

theorem shared_class_search_keeps_every_complete_C415_wire_and_rejection515 (p : Problem) :
    computeSharedSearchC415Packet515 p = computeFastIndexedVisitsC415Packet514 p := by
  have prepare := funext (a_single_common_search_index_keeps_every_verified_preparation515 p)
  simp only [computeSharedSearchC415Packet515, computeFastIndexedVisitsC415Packet514,prepare]

theorem each_packet_from_shared_search_replays_to_the_same_independent_source_and_where515
    (p : Problem) (w : CompactSparseC415Packet511) (made : computeSharedSearchC415Packet515 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  apply every_final_visited_index_emission_replays_to_the_same_original_where514
  rw [← shared_class_search_keeps_every_complete_C415_wire_and_rejection515]
  exact made

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
