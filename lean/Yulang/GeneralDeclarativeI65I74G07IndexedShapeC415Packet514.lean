import Yulang.GeneralDeclarativeI65I74G07ShapeOwnerIndex514

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def deriveIndexedShapeOnDemand514 (original snapshot : Raw511) (data : ReverseSccAdjacency514)
    (adj : DirectedAdjacencyIndex514) (anchor site : Nat) : Option SparseOldEscape511 :=
  let alias := exactClassAliasBit514 data
  let pool := originalMixedStructuralPool512 snapshot anchor
  let seen := strictSuccessorReach514 pool (rootIndexedShapeChildren514 adj data.label) site
  let reaches := fun n => pool.any (fun last => seen.contains (some last) && alias last n)
  if reaches site then none
  else
    let names := originalNamesInHistoricalOrder512 original site
    let scores := cacheHistoricalRankValuesByClass514 names data.label (oneOnDemandSccRankMask514 names data)
    let side := fun n => if alias site n then 0 else if reaches n then 1 else 2
    some (sparseHistoricalCandidateFromScoredRows514 scores side)

theorem the_shared_indexed_historical_shape_children_preserve_every_exact_escape514
    (s t : Raw511) (table : ReverseSccAdjacency514) (anchor site : Nat) :
    deriveIndexedShapeOnDemand514 s t table (shapeOwnerAdjacency514 t table.label) anchor site =
      deriveOnDemandHistoricalEscape514 s t table anchor site := by
  simp only [deriveIndexedShapeOnDemand514,deriveOnDemandHistoricalEscape514,
    the_owner_index_keeps_every_ordered_literal_child_list514]
  rfl

def discoverC415WithIndexedShapeOwners514 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let raw := sparseOriginalRawAliasTable514 s
  let tbl := indexStableNatAssociation514 raw.addresses
  let labels := indexedAliasAddressLookup514 tbl
  let adj := shapeOwnerAdjacency514 s labels
  discoverC415ThroughExactOldRawCallback513 p (rawSiteWithIndexedShapes514 s labels adj)
    (fun n => (indexing_shapes_and_the_guard_keeps_the_entire_original_raw_site_bit514 s labels n).trans
      (raw_structural_worklist_keeps_exactly_the_original_raw_site_cycle_bit514 s (fun a b => labels a == labels b)
        ((tree_indexed_raw_alias_graph_is_the_original_unindexed_label_read514 raw).trans
          (merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact514 s)) n))

theorem sharing_raw_shape_owner_rows_preserves_exact_dependent_C415_source514 (p : Problem) :
    discoverC415WithIndexedShapeOwners514 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def prepareIndexedShapePacketAt514 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let actual := trimmableGraphRelationships512 s
  let table := historicalReverseAdjacency514 actual
  let adj := shapeOwnerAdjacency514 actual table.label
  let rank := deriveIndexedShapeOnDemand514 s actual table adj v.rows.root
  let root ← rank v.rows.root
  let integer ← rank v.rows.intSlot
  let residual ← rank v.rows.residual
  let string ← rank v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

theorem the_shared_shape_owner_indices_preserve_the_original_prepared_wire514
    (p : Problem) (v : VerifiedClosed p) :
    prepareIndexedShapePacketAt514 p v = prepareC415OnDemandDirectedAt514 p v := by
  simp only [prepareIndexedShapePacketAt514,prepareC415OnDemandDirectedAt514,
    the_shared_indexed_historical_shape_children_preserve_every_exact_escape514]

def computeC415WithIndexedShapeOwners514 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverC415WithIndexedShapeOwners514 p).bind (prepareIndexedShapePacketAt514 p)

theorem indexed_shape_owners_preserve_all_complete_C415_packets_and_every_rejection514 (p : Problem) :
    computeC415WithIndexedShapeOwners514 p = computeC415OnDemandDirected514 p := by
  have prepare : prepareIndexedShapePacketAt514 p = prepareC415OnDemandDirectedAt514 p :=
    funext (the_shared_shape_owner_indices_preserve_the_original_prepared_wire514 p)
  simp only [computeC415WithIndexedShapeOwners514,computeC415OnDemandDirected514,prepare,
    sharing_raw_shape_owner_rows_preserves_exact_dependent_C415_source514,
    tree_indexed_reads_preserve_the_entire_original_dependent_C415_discovery514]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
