import Yulang.GeneralDeclarativeI65I74G07SparsePalette511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (rawNames)
open List410 (ExactEscapeWire checkExactEscape)

def deriveCompactSparseOldEscape511 (s : Raw511) (site : Nat) : Option SparseOldEscape511 :=
  (deriveCompactOldEscape511 s site).map (compactSparseHistory511 s site)

theorem the_computed_bounded_tables_pass_the_sparse_historical_check511
    (s : Raw511) (site : Nat) (w : SparseOldEscape511)
    (computed : deriveCompactSparseOldEscape511 s site = some w) :
    checkSparseOldEscape511 s site w = true ∧ w.entries.length = (rawNames s site).eraseDups.length ∧
      ∃ old, checkExactEscape s site old = true ∧
        w.palette.length = (usedRankValues511 s site old).length + 1 := by
  cases state : deriveCompactOldEscape511 s site with
  | none => simp [deriveCompactSparseOldEscape511,state] at computed
  | some old =>
    have exact : compactSparseHistory511 s site old = w := by
      simpa [deriveCompactSparseOldEscape511,state] using computed
    subst w
    have kept := compact_sparse_escape_keeps_the_entire_old_boolean_and_caps_both_tables511 s site old
    have yes := returned_compact_wire_passes_the_unchanged_old_C410_checker511 s site old state
    exact ⟨kept.1.trans yes,kept.2.1,old,yes,kept.2.2⟩

theorem compact_sparse_escape_production_is_exactly_the_original_witness_scope511
    (s : Raw511) (site : Nat) :
    (deriveCompactSparseOldEscape511 s site).isSome = true ↔
      ∃ w, checkExactEscape s site w = true := by
  constructor
  · intro found
    obtain ⟨w,ready⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨old,yes,_⟩ := (the_computed_bounded_tables_pass_the_sparse_historical_check511 s site w ready).2.2
    exact ⟨old,yes⟩
  · intro existsOld
    obtain ⟨w,ready⟩ := Option.isSome_iff_exists.mp
      ((compact_executable_certificate_exists_exactly_in_the_historical_wire_scope511 s site).mpr existsOld)
    simp [deriveCompactSparseOldEscape511,ready]

theorem the_compact_sparse_producer_does_not_expand_historical_scope511
    (s : Raw511) (site : Nat) :
    (deriveCompactSparseOldEscape511 s site).isSome = true ↔
    ¬ GeneralDeclarativeK2Alias321.AliasCycle (foldFlatRowsIntoBounds511 s)
      (GeneralDeclarativeGraphRows321.observed (foldFlatRowsIntoBounds511 s)) site :=
  (compact_sparse_escape_production_is_exactly_the_original_witness_scope511 s site).trans
    (an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511 s site)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
