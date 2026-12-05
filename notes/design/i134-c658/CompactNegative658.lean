import PacketChecks658
import FallbackExtensionActual657

open C657Fallback C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658Compact
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 1800000
attribute [local cbv_eval] String.contains_char_eq

theorem no_authored_stub : readReleaseStub exactRoot = none := by cbv

theorem no_producer : producerAt files q = none := by
  have sr : readUpperStatic655 files actualFront.entry q = some actualStatic := exact_static_read
  have no (x : BoundRow655) : readUpperProducer655 actualFront.entry actualStatic.terminal x = none := by
    have h : readReleaseStub actualFront.entry = none := no_authored_stub
    simp [readUpperProducer655,h]
  cases b : readBoundRow655 actualFront.entry actualStatic.terminal <;>
    simp [producerAt,exact_front_read,sr,b,no]

theorem no_evidence : readEvidence files q = none := by simp [readEvidence,no_producer]

/-- The original fallback is still valid without a producer, and
no substituted packet can make it an authored recursive producer. -/
theorem genuine_none_and_any_forgery_rejected658 :
    let r := ExtendedFallback657.literalFallback (.kept rowHead) (some exactMember)
    runReport files q = some ⟨r,none⟩ ∧
    ∀ e : ProducerEvidence, checkReport files q ⟨r,some e⟩ = false := by
  dsimp only
  have h : runReport files q =
      some ⟨.literalFallback (.kept rowHead) (some exactMember),none⟩ := by
    simp [runReport,original_extended_fallback_literal657,no_evidence]
  exact ⟨h,absent_evidence_rejects_forged_certificate658 ((report_exact658 _ _ _).mp h)⟩

#print axioms no_producer
#print axioms genuine_none_and_any_forgery_rejected658
end C658Compact
