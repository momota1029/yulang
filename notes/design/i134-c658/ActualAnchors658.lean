import ActualReport658
import PhysicalEvidence658

open C658Raw C658
open C657Fallback (rowHead exactMember)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658Source
set_option maxRecDepth 24000
set_option maxHeartbeats 38000000
set_option cbv.maxSteps 9000000
attribute [local cbv_eval] String.contains_char_eq

theorem actual_anchors_exact (e : ProducerEvidence) (h : EvidenceWritten files q e)
    (prod : ∃ g : GroundRelease, e.producer = ⟨C656OrdinaryPrelude.lexical,C656ProducePacket.src,C656ProducePacket.pick,g⟩) :
    e.anchors.recursive = ⟨"e.yu",13,501,522⟩ ∧
    e.anchors.release = ⟨"e.yu",14,524,542⟩ := by
  obtain ⟨g,eq⟩ := prod
  obtain ⟨_,_,⟨en,calls,recur,rest,entry,ordering,recSite,relSite,_,_⟩,_⟩ := h
  have er : en = root := Option.some.inj (((direct_entry_exact _ _ _).mpr entry).symm.trans root_read)
  subst en
  have eqn : root.core.reverse = tailBlock :: atBlock 13 :: (root.core.dropLast.dropLast).reverse := rfl
  rw [eqn] at ordering
  injection ordering with callEq more
  injection more with recEq _
  subst calls
  subst recur
  refine ⟨recSite,?_⟩
  rw [relSite,eq]
  rfl

/-- This theorem connects the positive source witness not only to the
authored relations, but directly to the exact release and recursion
offsets and to the existence of all seven original byte windows. -/
theorem actual_fallback_is_physically_anchored658 :
    ∃ e : ProducerEvidence,
      checkReport files q ⟨.literalFallback (.kept rowHead) (some exactMember),some e⟩ = true ∧
      e.anchors.recursive = ⟨"e.yu",13,501,522⟩ ∧
      e.anchors.release = ⟨"e.yu",14,524,542⟩ ∧
      AllSevenInOriginal files e := by
  obtain ⟨g,e,eq,_,orig,check,_⟩ := actual_retained_fallback658
  obtain ⟨a,b⟩ := actual_anchors_exact e orig ⟨g,eq⟩
  exact ⟨e,check,a,b,evidence_all_seven_in_original658 orig⟩

#print axioms actual_anchors_exact
#print axioms actual_fallback_is_physically_anchored658
end C658Source
