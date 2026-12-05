import Selection658
import Producer658
import PacketChecks658

open C658Raw C658
open C657Fallback (rowHead exactMember runExtendedFallback657 ExtendedFallback657)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658Source

/-- A real original-file fixture returning the fallback body together
with the earlier producer, both in the same original entry occurrence.
None of the returned witness fields is an input to the observer. -/
theorem actual_retained_fallback658 :
    ∃ (g : GroundRelease) (e : ProducerEvidence), e.producer = ⟨C656OrdinaryPrelude.lexical,C656ProducePacket.src,C656ProducePacket.pick,g⟩ ∧
      runReport files q = some ⟨.literalFallback (.kept rowHead) (some exactMember),some e⟩ ∧
      EvidenceWritten files q e ∧
      checkReport files q ⟨.literalFallback (.kept rowHead) (some exactMember),some e⟩ = true ∧
      checkReport files q ⟨.literalFallback (.kept rowHead) (some exactMember),none⟩ = false := by
  obtain ⟨g,source,_⟩ := actual_producer658
  obtain ⟨e,ge,evidence,pass⟩ := evidence_total_on_authored_producer658 source
  have f := fallback_seen658
  have rd : runReport files q = some ⟨.literalFallback (.kept rowHead) (some exactMember),some e⟩ := by
    simp [runReport,f,pass]
  have hw := (report_exact658 _ _ _).mp rd
  exact ⟨g,e,ge,rd,evidence,(checked_report_exact658 _ _ _).mpr hw,
    retained_evidence_cannot_be_dropped658 hw⟩

#print axioms actual_retained_fallback658
end C658Source
