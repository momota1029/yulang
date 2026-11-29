import Yulang.GeneralDeclarativeI65I74G07C415CertificateTransport511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedWire RowsWire VerifiedClosed readRows415 replayClosed415)

structure CompactSparseC415Packet511 where
  rows : RowsWire
  parentOrdinal : Nat
  childOrdinal : Nat
  rootEscape : SparseOldEscape511
  intEscape : SparseOldEscape511
  childEscape : SparseOldEscape511
  strEscape : SparseOldEscape511

def compressC415Escapes511 (p : Problem) (w : ClosedWire) : Option CompactSparseC415Packet511 := do
  let a ← readRows415 p w.rows
  let s := p.state.core.current.ordinary
  pure ⟨w.rows,w.parentOrdinal,w.childOrdinal,
    compactSparseHistory511 s a.root w.rootEscape,compactSparseHistory511 s a.intSlot w.intEscape,
    compactSparseHistory511 s a.residual w.childEscape,compactSparseHistory511 s a.strSlot w.strEscape⟩

def expandC415Escapes511 (p : Problem) (w : CompactSparseC415Packet511) : Option ClosedWire := do
  let a ← readRows415 p w.rows
  let s := p.state.core.current.ordinary
  pure ⟨w.rows,w.parentOrdinal,w.childOrdinal,
    historyOfSparse511 s a.root w.rootEscape,historyOfSparse511 s a.intSlot w.intEscape,
    historyOfSparse511 s a.residual w.childEscape,historyOfSparse511 s a.strSlot w.strEscape⟩

def replaySparseC415ByExpansion511 (p : Problem) (w : CompactSparseC415Packet511) :
    Option (VerifiedClosed p) :=
  (expandC415Escapes511 p w).bind (replayClosed415 p)

private theorem expanding_a_compacted_escape_agrees_with_every_old_boolean511
    (s : Raw511) (site : Nat) (w : List410.ExactEscapeWire) :
    List410.checkExactEscape s site w =
      List410.checkExactEscape s site (historyOfSparse511 s site (compactSparseHistory511 s site w)) :=
  ((expansion_of_any_sparse_certificate_preserves_the_exact_check511 ..).trans
    (compact_sparse_escape_keeps_the_entire_old_boolean_and_caps_both_tables511 s site w).1).symm

theorem compact_packet_roundtrip_preserves_the_exact_old_C415_replay_result511
    (p : Problem) (w : ClosedWire) :
    (compressC415Escapes511 p w).bind (replaySparseC415ByExpansion511 p) =
      replayClosed415 p w := by
  let s := p.state.core.current.ordinary
  cases got : readRows415 p w.rows with
  | none => simp [compressC415Escapes511,replayClosed415,got,Bind.bind,Option.bind]
  | some a =>
    let r := historyOfSparse511 s a.root (compactSparseHistory511 s a.root w.rootEscape)
    let i := historyOfSparse511 s a.intSlot (compactSparseHistory511 s a.intSlot w.intEscape)
    let c := historyOfSparse511 s a.residual (compactSparseHistory511 s a.residual w.childEscape)
    let l := historyOfSparse511 s a.strSlot (compactSparseHistory511 s a.strSlot w.strEscape)
    simp only [compressC415Escapes511,replaySparseC415ByExpansion511,expandC415Escapes511,
      got,Bind.bind,Option.bind,Pure.pure]
    change replayClosed415 p (rekeyC415Escapes511 w r i c l) = replayClosed415 p w
    symm
    apply C415_exact_replay_reads_only_four_rank_check_booleans511
    intro b same
    have eq : b = a := Option.some.inj (same.symm.trans got)
    subst b
    exact ⟨expanding_a_compacted_escape_agrees_with_every_old_boolean511 ..,
      expanding_a_compacted_escape_agrees_with_every_old_boolean511 ..,
      expanding_a_compacted_escape_agrees_with_every_old_boolean511 ..,
      expanding_a_compacted_escape_agrees_with_every_old_boolean511 ..⟩

theorem compact_sparse_C415_reaches_exactly_the_old_verified_source_objects511
    (p : Problem) (v : VerifiedClosed p) :
    (∃ w, replaySparseC415ByExpansion511 p w = some v) ↔ ∃ w, replayClosed415 p w = some v := by
  constructor
  · rintro ⟨w,yes⟩
    cases got : expandC415Escapes511 p w with
    | none => simp [replaySparseC415ByExpansion511,got,Option.bind] at yes
    | some old => exact ⟨old,by simpa [replaySparseC415ByExpansion511,got,Option.bind] using yes⟩
  · rintro ⟨old,yes⟩
    have replay := (compact_packet_roundtrip_preserves_the_exact_old_C415_replay_result511 p old).trans yes
    cases got : compressC415Escapes511 p old with
    | none => simp [got,Option.bind] at replay
    | some w => exact ⟨w,by simpa [got,Option.bind] using replay⟩

def computeCompactSparseC415Packet511 (p : Problem) : Option CompactSparseC415Packet511 :=
  (computeHistoricalC415CompactPacket511 p).bind (compressC415Escapes511 p)

theorem computation_of_sparse_C415_can_reuse_every_previously_verified_source_object511
    (p : Problem) (v : VerifiedClosed p) :
    (∃ w, computeCompactSparseC415Packet511 p = some w ∧ replaySparseC415ByExpansion511 p w = some v) ↔
      ∃ w, replayClosed415 p w = some v := by
  constructor
  · rintro ⟨w,_,yes⟩
    exact (compact_sparse_C415_reaches_exactly_the_old_verified_source_objects511 p v).mp ⟨w,yes⟩
  · rintro ⟨old,accepted⟩
    have exactScope :=
      (discovery_and_four_rank_checks_are_exactly_the_historical_C415_wire_scope511 p v).mp ⟨old,accepted⟩
    obtain ⟨compact,computed,yes⟩ := all_historical_c415_source_objects_have_a_computed_compact_packet511
      exactScope.1 exactScope.2
    have transport := (compact_packet_roundtrip_preserves_the_exact_old_C415_replay_result511 p compact).trans yes
    cases encoded : compressC415Escapes511 p compact with
    | none => simp [encoded,Option.bind] at transport
    | some w => exact ⟨w,by simp [computeCompactSparseC415Packet511,computed,encoded,Option.bind],
        by simpa [encoded,Option.bind] using transport⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
