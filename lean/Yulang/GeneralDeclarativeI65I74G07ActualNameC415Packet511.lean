import Yulang.GeneralDeclarativeI65I74G07RuntimeActualNameEscape511
import Yulang.GeneralDeclarativeI65I74G07DirectSparseC415SourceChecks511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedWire VerifiedClosed readRows415 replayClosed415)

def computeActualNameSparseC415Packet511 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverOldClosedSelection511 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let root ← deriveActualNameOldEscape511 s v.rows.root
  let integer ← deriveActualNameOldEscape511 s v.rows.intSlot
  let residual ← deriveActualNameOldEscape511 s v.rows.residual
  let string ← deriveActualNameOldEscape511 s v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none

theorem the_no_dense_producer_reaches_every_exact_old_C415_source_object511
    (p : Problem) (v : VerifiedClosed p) :
    (∃ w, computeActualNameSparseC415Packet511 p = some w ∧
        replaySparseC415Direct511 p w = some v) ↔
      ∃ w, replayClosed415 p w = some v := by
  constructor
  · rintro ⟨w,_,got⟩
    exact (compact_sparse_C415_reaches_exactly_the_old_verified_source_objects511 p v).mp
      ⟨w,(direct_sparse_replay_never_changes_any_legacy_result511 p w).symm.trans got⟩
  · rintro ⟨old,accepted⟩
    have compatible :=
      (discovery_and_four_rank_checks_are_exactly_the_historical_C415_wire_scope511 p v).mp ⟨old,accepted⟩
    let s := p.state.core.current.ordinary
    have sites := (rank_compatibility_tests_exactly_the_four_old_wire_obligations511 v).mp compatible.2
    have make (n : Nat) (active : n ∈ fourHistoricalC415Sites511 v) :
        ∃ w, deriveActualNameOldEscape511 s n = some w ∧
          List410.checkExactEscape s n (historyOfSparse511 s n w) = true := by
      obtain ⟨w,ready⟩ := Option.isSome_iff_exists.mp
        ((actual_name_sparse_producer_exists_exactly_for_the_original_C410_scope511 s n).mpr (sites n active))
      exact ⟨w,ready,(expansion_of_any_sparse_certificate_preserves_the_exact_check511 s n w).trans
        (actual_name_sparse_producer_returns_a_verified_historical_certificate511 s n w ready)⟩
    obtain ⟨r,gotR,okR⟩ := make v.rows.root (by simp [fourHistoricalC415Sites511])
    obtain ⟨i,gotI,okI⟩ := make v.rows.intSlot (by simp [fourHistoricalC415Sites511])
    obtain ⟨c,gotC,okC⟩ := make v.rows.residual (by simp [fourHistoricalC415Sites511])
    obtain ⟨l,gotL,okL⟩ := make v.rows.strSlot (by simp [fourHistoricalC415Sites511])
    obtain ⟨rows,computed,readRows⟩ := computed_closed_row_positions_replay_every_original_source_rows_object511 p v.rows
    have parts := discovered_closed_selection_contains_exact_reader_steps511 compatible.1
    obtain ⟨jp,atParent⟩ := discovered_parent_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
      v.parent parts.2.1 (historyOfSparse511 s v.rows.intSlot i) okI
    obtain ⟨jc,atChild⟩ := discovered_child_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
      v.child parts.2.2 (historyOfSparse511 s v.rows.strSlot l) okL
    have eP := old_closed_parent_read_never_renumbers_the_declaration511 atParent
    have eC := old_closed_child_read_never_renumbers_the_declaration511 atChild
    subst jp jc
    let packet : CompactSparseC415Packet511 :=
      ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,r,i,c,l⟩
    have direct : replaySparseC415Direct511 p packet = some v := by
      rw [direct_sparse_replay_never_changes_any_legacy_result511]
      simp [replaySparseC415ByExpansion511,expandC415Escapes511,replayClosed415,packet,s,readRows,
        okR,okC,atParent,atChild]
    refine ⟨packet,?_,direct⟩
    dsimp only [s] at gotR gotI gotC gotL
    unfold computeActualNameSparseC415Packet511
    simp only [compatible.1,computed,gotR,gotI,gotC,gotL,Bind.bind,Option.bind]
    change (if (replaySparseC415Direct511 p packet).isSome then some packet else none) = some packet
    simp [direct]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
