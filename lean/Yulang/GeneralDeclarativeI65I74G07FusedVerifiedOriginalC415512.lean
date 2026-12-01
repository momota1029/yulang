import Yulang.GeneralDeclarativeI65I74G07SparseOriginalReplayFromReceipts512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def prepareFusedOriginalC415At512 (p : Problem) (v : VerifiedClosed p) : Option CompactSparseC415Packet511 := do
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let table := (buildMaterializedOriginalTables512 s v.rows.root).read
  let root ← deriveUsingOriginalTables512 s table v.rows.root
  let integer ← deriveUsingOriginalTables512 s table v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s table v.rows.residual
  let string ← deriveUsingOriginalTables512 s table v.rows.strSlot
  some ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩

def computeFusedVerifiedOriginalC415Packet512 (p : Problem) : Option CompactSparseC415Packet511 :=
  (discoverOldClosedSelection511 p).bind (prepareFusedOriginalC415At512 p)

theorem an_original_prepared_packet_already_replays_without_any_final_dynamic_guard512
    (p : Problem) (v : VerifiedClosed p) (w : CompactSparseC415Packet511)
    (found : discoverOldClosedSelection511 p = some v)
    (made : prepareFusedOriginalC415At512 p v = some w) :
    replaySparseC415Direct511 p w = some v := by
  unfold prepareFusedOriginalC415At512 at made
  obtain ⟨rows,addresses,made⟩ := Option.bind_eq_some_iff.mp made
  dsimp only at made
  obtain ⟨root,a,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨integer,b,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨residual,c,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨string,d,made⟩ := Option.bind_eq_some_iff.mp made
  cases Option.some.inj made
  exact four_exact_sparse_receipts_with_original_addresses_replay_the_very_same_source512
    p v rows root integer residual string found
    (the_actual_row_address_builder_is_exact_for_every_returned_value512 p v rows addresses)
    ⟨a_materialized_original_table_producer_can_only_return_a_valid_sparse_site_receipt512 _ _ _ _ a,
      a_materialized_original_table_producer_can_only_return_a_valid_sparse_site_receipt512 _ _ _ _ b,
      a_materialized_original_table_producer_can_only_return_a_valid_sparse_site_receipt512 _ _ _ _ c,
      a_materialized_original_table_producer_can_only_return_a_valid_sparse_site_receipt512 _ _ _ _ d⟩

theorem the_fused_producer_only_returns_an_independently_discovered_original_verified_object512
    (p : Problem) (w : CompactSparseC415Packet511)
    (made : computeFusedVerifiedOriginalC415Packet512 p = some w) :
    ∃ v, discoverOldClosedSelection511 p = some v ∧ replaySparseC415Direct511 p w = some v := by
  obtain ⟨v,source,prepared⟩ := Option.bind_eq_some_iff.mp made
  exact ⟨v,source,
    an_original_prepared_packet_already_replays_without_any_final_dynamic_guard512 p v w source prepared⟩

def enforceOriginalReplayGuard512 (p : Problem) (w : CompactSparseC415Packet511) :
    Option CompactSparseC415Packet511 :=
  if (replaySparseC415Direct511 p w).isSome then some w else none

theorem old_materialized_producer_is_exactly_the_fused_result_then_the_replay_guard512 (p : Problem) :
    computeMaterializedOriginalC415Packet512 p =
      (computeFusedVerifiedOriginalC415Packet512 p).bind (enforceOriginalReplayGuard512 p) := by
  unfold computeMaterializedOriginalC415Packet512 computeFusedVerifiedOriginalC415Packet512
    prepareFusedOriginalC415At512 enforceOriginalReplayGuard512
  simp only [Bind.bind,Option.bind_assoc] <;> rfl

theorem the_proved_fused_producer_returns_exactly_the_same_wire_and_rejection_as_the_guarded_one512
    (p : Problem) :
    computeFusedVerifiedOriginalC415Packet512 p = computeMaterializedOriginalC415Packet512 p := by
  rw [old_materialized_producer_is_exactly_the_fused_result_then_the_replay_guard512]
  cases computed : computeFusedVerifiedOriginalC415Packet512 p with
  | none => rfl
  | some w =>
    obtain ⟨v,_,yes⟩ :=
      the_fused_producer_only_returns_an_independently_discovered_original_verified_object512 p w computed
    simp [Option.bind,enforceOriginalReplayGuard512,yes]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
