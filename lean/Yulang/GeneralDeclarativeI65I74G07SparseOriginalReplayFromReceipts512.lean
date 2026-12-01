import Yulang.GeneralDeclarativeI65I74G07MaterializedOriginalC415512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open Checker408 (Problem)
open ClosedResidual415 (RowsWire VerifiedClosed readRows415 replayClosed415)
open List410 (checkExactEscape)

theorem four_exact_sparse_receipts_with_original_addresses_replay_the_very_same_source512
    (p : Problem) (v : VerifiedClosed p) (rows : RowsWire) (root integer residual string : SparseOldEscape511)
    (selected : discoverOldClosedSelection511 p = some v)
    (addressed : readRows415 p rows = some v.rows)
    (ok : let s := p.state.core.current.ordinary
      checkSparseOldEscape511 s v.rows.root root = true ∧
      checkSparseOldEscape511 s v.rows.intSlot integer = true ∧
      checkSparseOldEscape511 s v.rows.residual residual = true ∧
      checkSparseOldEscape511 s v.rows.strSlot string = true) :
    replaySparseC415Direct511 p
      ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩ = some v := by
  let s := p.state.core.current.ordinary
  have become (n : Nat) (w : SparseOldEscape511) (yes : checkSparseOldEscape511 s n w = true) :
      checkExactEscape s n (historyOfSparse511 s n w) = true :=
    (expansion_of_any_sparse_certificate_preserves_the_exact_check511 s n w).trans yes
  have bits := discovered_closed_selection_contains_exact_reader_steps511 selected
  obtain ⟨parentOrdinal,parentRead⟩ :=
    discovered_parent_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
      v.parent bits.2.1 (historyOfSparse511 s v.rows.intSlot integer) (become _ _ ok.2.1)
  obtain ⟨childOrdinal,childRead⟩ :=
    discovered_child_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
      v.child bits.2.2 (historyOfSparse511 s v.rows.strSlot string) (become _ _ ok.2.2.2)
  have exactParent := old_closed_parent_read_never_renumbers_the_declaration511 parentRead
  have exactChild := old_closed_child_read_never_renumbers_the_declaration511 childRead
  subst parentOrdinal childOrdinal
  rw [direct_sparse_replay_never_changes_any_legacy_result511]
  simp [replaySparseC415ByExpansion511,expandC415Escapes511,replayClosed415,addressed,s,
    become _ _ ok.1,become _ _ ok.2.2.1,parentRead,childRead]

theorem the_actual_row_address_builder_is_exact_for_every_returned_value512
    (p : Problem) (v : VerifiedClosed p) (rows : RowsWire)
    (addresses : computeHistoricalC415RowAddresses511 p v.rows = some rows) :
    readRows415 p rows = some v.rows := by
  obtain ⟨found,made,checked⟩ := computed_closed_row_positions_replay_every_original_source_rows_object511 p v.rows
  have same := Option.some.inj (addresses.symm.trans made)
  simpa [same] using checked

theorem a_materialized_original_table_producer_can_only_return_a_valid_sparse_site_receipt512
    (s : Raw511) (anchor site : Nat) (w : SparseOldEscape511)
    (got : deriveUsingOriginalTables512 s (buildMaterializedOriginalTables512 s anchor).read site = some w) :
    checkSparseOldEscape511 s site w = true := by
  rw [reading_materialized_original_tables_is_exactly_reading_the_shared_graph512,
    an_escape_wire_using_shared_original_tables_is_pointwise_equal_to_the_old_wire512] at got
  exact actual_name_sparse_producer_returns_a_verified_historical_certificate511 s site w got

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
