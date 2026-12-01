import Yulang.GeneralDeclarativeI65I74G07C415CompleteRowDiscovery511
import Yulang.GeneralDeclarativeI65I74G07C415KeepActualOrdinals511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem Result)
open ClosedResidual415 (VerifiedClosed ClosedWire replayClosed415)
open Check408 (matchesNoWrites_exact408)

theorem all_historical_c415_source_objects_have_a_computed_compact_packet511
    {p : Problem} {v : VerifiedClosed p}
    (source : discoverOldClosedSelection511 p = some v)
    (compat : historicalC415RankCompatible511 v = true) :
    ∃ wire, computeHistoricalC415CompactPacket511 p = some wire ∧ replayClosed415 p wire = some v := by
  let cur := p.state.core.current.ordinary
  have sites := (rank_compatibility_tests_exactly_the_four_old_wire_obligations511 v).mp compat
  have buildAt (n : Nat) (active : n ∈ fourHistoricalC415Sites511 v) :
      ∃ wire, deriveCompactOldEscape511 cur n = some wire ∧ List410.checkExactEscape cur n wire = true := by
    obtain ⟨wire,derived⟩ := Option.isSome_iff_exists.mp
      ((compact_executable_certificate_exists_exactly_in_the_historical_wire_scope511 cur n).mpr (sites n active))
    exact ⟨wire,derived,returned_compact_wire_passes_the_unchanged_old_C410_checker511 cur n wire derived⟩
  obtain ⟨r,gotR,safeR⟩ := buildAt v.rows.root (by simp [fourHistoricalC415Sites511])
  obtain ⟨i,gotI,safeI⟩ := buildAt v.rows.intSlot (by simp [fourHistoricalC415Sites511])
  obtain ⟨c,gotC,safeC⟩ := buildAt v.rows.residual (by simp [fourHistoricalC415Sites511])
  obtain ⟨l,gotL,safeL⟩ := buildAt v.rows.strSlot (by simp [fourHistoricalC415Sites511])
  obtain ⟨rows,computed,known⟩ := computed_closed_row_positions_replay_every_original_source_rows_object511 p v.rows
  have parts := discovered_closed_selection_contains_exact_reader_steps511 source
  obtain ⟨jp,atParent⟩ := discovered_parent_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
    v.parent parts.2.1 i safeI
  obtain ⟨jc,atChild⟩ := discovered_child_is_replayable_by_its_original_declaration_and_a_legal_old_escape511
    v.child parts.2.2 l safeL
  have exactP := old_closed_parent_read_never_renumbers_the_declaration511 atParent
  have exactC := old_closed_child_read_never_renumbers_the_declaration511 atChild
  subst jp jc
  let wire : ClosedWire := ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,r,i,c,l⟩
  have replayed : replayClosed415 p wire = some v := by
    simp [replayClosed415,wire,cur,known,safeR,safeC,atParent,atChild]
  refine ⟨wire,?_,replayed⟩
  dsimp only [cur] at gotR gotI gotC gotL
  unfold computeHistoricalC415CompactPacket511
  simp only [source,computed,gotR,gotI,gotC,gotL,Bind.bind,Option.bind]
  change (if (replayClosed415 p wire).isSome then some wire else none) = some wire
  simp [replayed]

theorem compact_c415_full_packet_exists_exactly_when_some_historical_packet_exists511
    (p : Problem) :
    (computeHistoricalC415CompactPacket511 p).isSome = true ↔
    ∃ (w : ClosedWire) (v : VerifiedClosed p), replayClosed415 p w = some v := by
  constructor
  · intro found
    obtain ⟨w,got⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨v,verified,_⟩ := computational_C415_packet_replays_the_exact_same_independently_read_tree511 p w got
    exact ⟨w,v,verified⟩
  · rintro ⟨w,v,old⟩
    have both := (discovery_and_four_rank_checks_are_exactly_the_historical_C415_wire_scope511 p v).mp ⟨w,old⟩
    obtain ⟨new,has,_⟩ := all_historical_c415_source_objects_have_a_computed_compact_packet511 both.1 both.2
    exact Option.isSome_iff_exists.mpr ⟨new,has⟩

theorem the_same_previously_accepted_report_can_use_the_computed_compact_c415_packet511
    (p : Problem) (r : Result) (old : ClosedWire)
    (yes : ClosedResidual415.check p r (.closedRows old) = true) :
    ∃ compact, computeHistoricalC415CompactPacket511 p = some compact ∧
      ClosedResidual415.check p r (.closedRows compact) = true := by
  obtain ⟨v,read,same⟩ := ClosedResidual415.checked_closed_rows_reflect_original415 p r old yes
  have both := (discovery_and_four_rank_checks_are_exactly_the_historical_C415_wire_scope511 p v).mp ⟨old,read⟩
  obtain ⟨w,built,verified⟩ := all_historical_c415_source_objects_have_a_computed_compact_packet511 both.1 both.2
  exact ⟨w,built,by simp [ClosedResidual415.check,verified,same,matchesNoWrites_exact408,
    ClosedResidual415.exactReport]⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
