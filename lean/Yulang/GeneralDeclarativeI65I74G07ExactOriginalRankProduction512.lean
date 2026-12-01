import Yulang.GeneralDeclarativeI65I74G07ExactOriginalRankCandidate512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414 (checkRawSiteCycle496 check_raw_site_cycle_exact496)

theorem one_shared_original_table_supplies_the_exact_folded_preflight_at_any_site512
    (s : Raw511) (anchor site : Nat) :
    sharedNonemptyReachOn512 (sharedOriginalRankTables512 s anchor) site site =
      checkRawSiteCycle496 (foldFlatRowsIntoBounds511 s) site := by
  apply Bool.eq_iff_iff.mpr
  exact (the_shared_source_table_reads_exactly_the_same_nonempty_folded_path512 s anchor site site).trans
    (check_raw_site_cycle_exact496 ..).symm

def deriveUsingOriginalTables512 (s : Raw511) (table : SharedOriginalRankTables512)
    (site : Nat) : Option SparseOldEscape511 :=
  if sharedNonemptyReachOn512 table site site then none
  else some (sparseCandidateFromOriginalTables512 s table site)

theorem an_escape_wire_using_shared_original_tables_is_pointwise_equal_to_the_old_wire512
    (s : Raw511) (anchor site : Nat) :
    deriveUsingOriginalTables512 s (sharedOriginalRankTables512 s anchor) site =
      deriveActualNameOldEscape511 s site := by
  simp only [deriveUsingOriginalTables512,deriveActualNameOldEscape511,
    one_shared_original_table_supplies_the_exact_folded_preflight_at_any_site512,
    original_graph_candidate_is_the_exact_same_old_folded_sparse_packet512]

def computeSharedOriginalC415Packet512 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverOldClosedSelection511 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let table := sharedOriginalRankTables512 s v.rows.root
  let root ← deriveUsingOriginalTables512 s table v.rows.root
  let integer ← deriveUsingOriginalTables512 s table v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s table v.rows.residual
  let string ← deriveUsingOriginalTables512 s table v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none

theorem the_single_shared_original_graph_produces_the_exact_same_entire_C415_wire512
    (p : Problem) :
    computeSharedOriginalC415Packet512 p = computeActualNameSparseC415Packet511 p := by
  simp only [computeSharedOriginalC415Packet512,computeActualNameSparseC415Packet511,
    an_escape_wire_using_shared_original_tables_is_pointwise_equal_to_the_old_wire512]

theorem replay_after_one_original_graph_returns_the_exact_same_verified_source_object512
    (p : Problem) :
    (computeSharedOriginalC415Packet512 p).bind (replaySparseC415Direct511 p) =
      replayComputedDenseC415512 p := by
  rw [the_single_shared_original_graph_produces_the_exact_same_entire_C415_wire512,
    dense_and_actual_name_computed_c415_replays_are_pointwise_identical512]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
