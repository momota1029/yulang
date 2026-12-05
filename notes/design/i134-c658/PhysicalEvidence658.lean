import PacketChecks658

open C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658

/-- Every retained position names a real half-open UTF-8 byte window
in the indicated original file, not merely a spelling in a copy. -/
def AllSevenInOriginal (files : List OriginalFile) (e : ProducerEvidence) : Prop :=
  WindowInOriginal files e.producer.source.recursion.emit.toUTF8 e.anchors.recursive ∧
  WindowInOriginal files e.producer.source.producer.emit.toUTF8 e.anchors.release ∧
  WindowInOriginal files (projectedRhs655 e.producer.projection).toUTF8 e.projection.rhs ∧
  WindowInOriginal files e.producer.release.left.ty.nominal.toUTF8 e.windows.left.typeAt ∧
  WindowInOriginal files (Body.string e.producer.release.left.body.text).emit.toUTF8 e.windows.left.bodyAt ∧
  WindowInOriginal files e.producer.release.right.ty.nominal.toUTF8 e.windows.right.typeAt ∧
  WindowInOriginal files (Body.string e.producer.release.right.body.text).emit.toUTF8 e.windows.right.bodyAt

theorem evidence_all_seven_in_original658 {files : List OriginalFile}
    {q : OriginalOccurrence} {e : ProducerEvidence} (h : EvidenceWritten files q e) :
    AllSevenInOriginal files e := by
  obtain ⟨_,⟨⟨⟨_,_,_,_,lt⟩,⟨_,_,_,_,lb⟩⟩,⟨⟨_,_,_,_,rt⟩,⟨_,_,_,_,rb⟩⟩⟩,
    ⟨_,_,_,_,_,_,_,_,a,b⟩,⟨_,_,_,_,_,_,_,r⟩⟩ := h
  exact ⟨a,b,r,lt,lb,rt,rb⟩

theorem accepted_fallback_all_seven_in_original658 {files : List OriginalFile}
    {q : OriginalOccurrence} {e : ProducerEvidence} {role member}
    (check : checkReport files q ⟨.literalFallback role member,some e⟩ = true) :
    AllSevenInOriginal files e :=
  evidence_all_seven_in_original658 ((checked_report_exact658 _ _ _).mp check).2

/-- For the same original files and occurrence, swapping physical
windows is rejected whenever it changes the report, even if the
window strings themselves happen to be equal. -/
theorem different_packet_rejected658 {files : List OriginalFile} {q : OriginalOccurrence}
    {r s : Report658} (accepted : checkReport files q r = true) (changed : s ≠ r) :
    checkReport files q s = false := by
  cases other : checkReport files q s with
  | false => rfl
  | true => exact False.elim (changed (authored_report_unique658
      ((checked_report_exact658 _ _ _).mp other) ((checked_report_exact658 _ _ _).mp accepted)))

#print axioms evidence_all_seven_in_original658
#print axioms accepted_fallback_all_seven_in_original658
#print axioms different_packet_rejected658
end C658
