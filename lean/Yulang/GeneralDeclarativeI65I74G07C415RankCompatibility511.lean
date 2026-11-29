import Yulang.GeneralDeclarativeI65I74G07C415ReifyClosedRows511
import Yulang.GeneralDeclarativeI65I74G07C415ReifyBodies511
import Yulang.GeneralDeclarativeI65I74G07C410FoldedRanks511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed ClosedWire ClosedRows ClosedParent ClosedChild
  readParent415 readChild415 replayClosed415)
open List410 (checkExactEscape ExactEscapeWire)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)
open OpenTail414 (checkRawSiteCycle496)

def fourHistoricalC415Sites511 {p : Problem} (v : VerifiedClosed p) : List Nat :=
  [v.rows.root,v.rows.intSlot,v.rows.residual,v.rows.strSlot]

/-- A diagnostic for the exact historical representation, not a K2 priority. -/
def historicalC415RankCompatible511 {p : Problem} (v : VerifiedClosed p) : Bool :=
  let folded := foldFlatRowsIntoBounds511 p.state.core.current.ordinary
  (fourHistoricalC415Sites511 v).all (fun n => !checkRawSiteCycle496 folded n)

theorem rank_compatibility_tests_exactly_the_four_old_wire_obligations511
    {p : Problem} (v : VerifiedClosed p) :
    historicalC415RankCompatible511 v = true ↔
    ∀ n ∈ fourHistoricalC415Sites511 v,
      ∃ w, checkExactEscape p.state.core.current.ordinary n w = true := by
  unfold historicalC415RankCompatible511
  simp only [List.all_eq_true]
  have exactAt (n : Nat) :
      (!checkRawSiteCycle496 (foldFlatRowsIntoBounds511 p.state.core.current.ordinary) n) = true ↔
      ∃ w, checkExactEscape p.state.core.current.ordinary n w = true := by
    have negTest : ∀ b : Bool, (!b) = true ↔ b = false := by intro b; cases b <;> decide
    rw [negTest,existing_raw_site_test_is_clear_exactly_without_the_original_cycle511]
    exact (an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511 ..).symm
  exact ⟨fun h n present => (exactAt n).mp (h n present),
    fun h n present => (exactAt n).mpr (h n present)⟩

theorem original_legacy_wire_is_reifiable_when_the_four_old_checks_pass511
    {p : Problem} {v : VerifiedClosed p} (found : discoverOldClosedSelection511 p = some v)
    (compatible : historicalC415RankCompatible511 v = true) :
    ∃ w : ClosedWire, replayClosed415 p w = some v := by
  have each := (rank_compatibility_tests_exactly_the_four_old_wire_obligations511 v).mp compatible
  obtain ⟨root,atRoot⟩ := each v.rows.root (by simp [fourHistoricalC415Sites511])
  obtain ⟨field,atField⟩ := each v.rows.intSlot (by simp [fourHistoricalC415Sites511])
  obtain ⟨remain,atRemain⟩ := each v.rows.residual (by simp [fourHistoricalC415Sites511])
  obtain ⟨leaf,atLeaf⟩ := each v.rows.strSlot (by simp [fourHistoricalC415Sites511])
  obtain ⟨rows,seenRows⟩ := exact_actual_closed_rows_have_physical_addresses_for_the_historical_packet511 p v.rows
  have localSteps := discovered_closed_selection_contains_exact_reader_steps511 found
  obtain ⟨i,parent⟩ := discovered_parent_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
    v.parent localSteps.2.1 field atField
  obtain ⟨j,child⟩ := discovered_child_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
    v.child localSteps.2.2 leaf atLeaf
  refine ⟨⟨rows,i,j,root,field,remain,leaf⟩,?_⟩
  simp [replayClosed415,seenRows,atRoot,atRemain,parent,child]

private theorem old_parent_has_literal_escape511 {s q} {a : ClosedRows s q} {i w}
    {v : ClosedParent a} (positive : readParent415 a i w = some v) :
    checkExactEscape s.core.current.ordinary a.intSlot w = true := by
  unfold readParent415 at positive
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp positive
  dsimp only at h
  by_cases yes : checkExactEscape s.core.current.ordinary a.intSlot w = true
  · exact yes
  · rw [dite_eq_right yes] at h
    contradiction

private theorem old_child_has_literal_escape511 {s q} {a : ClosedRows s q} {p : ClosedParent a} {i w}
    {v : ClosedChild p} (positive : readChild415 p i w = some v) :
    checkExactEscape s.core.current.ordinary a.strSlot w = true := by
  unfold readChild415 at positive
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp positive
  dsimp only at h
  by_cases yes : checkExactEscape s.core.current.ordinary a.strSlot w = true
  · exact yes
  · rw [dite_eq_right yes] at h
    contradiction

theorem historical_packet_forces_all_four_old_rank_checks511
    {p : Problem} {v : VerifiedClosed p} {w : ClosedWire} (old : replayClosed415 p w = some v) :
    historicalC415RankCompatible511 v = true := by
  unfold replayClosed415 at old
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp old
  dsimp only at h
  by_cases atRoot : checkExactEscape p.state.core.current.ordinary a.root w.rootEscape = true
  · rw [dite_eq_left atRoot] at h
    by_cases atSub : checkExactEscape p.state.core.current.ordinary a.residual w.childEscape = true
    · rw [dite_eq_left atSub] at h
      obtain ⟨parent,parentScan,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨child,childScan,h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      apply (rank_compatibility_tests_exactly_the_four_old_wire_obligations511 _).mpr
      intro n member
      simp only [fourHistoricalC415Sites511,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl
      · exact ⟨_,atRoot⟩
      · exact ⟨_,old_parent_has_literal_escape511 parentScan⟩
      · exact ⟨_,atSub⟩
      · exact ⟨_,old_child_has_literal_escape511 childScan⟩
    · rw [dite_eq_right atSub] at h; contradiction
  · rw [dite_eq_right atRoot] at h; contradiction

theorem discovery_and_four_rank_checks_are_exactly_the_historical_C415_wire_scope511
    (p : Problem) (v : VerifiedClosed p) :
    (∃ w, replayClosed415 p w = some v) ↔
      discoverOldClosedSelection511 p = some v ∧ historicalC415RankCompatible511 v = true := by
  constructor
  · rintro ⟨w,accepted⟩
    exact ⟨discovery_reproduces_every_old_verified_C415_source_object511 p w v accepted,
      historical_packet_forces_all_four_old_rank_checks511 accepted⟩
  · rintro ⟨found,compatible⟩
    exact original_legacy_wire_is_reifiable_when_the_four_old_checks_pass511 found compatible

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
