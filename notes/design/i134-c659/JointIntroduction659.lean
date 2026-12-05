import DecisionJoin659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659

theorem joint_from_actual_old_read659 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} {p : InputRead} (old : runFinalView655 files q = some v)
    (src : ordinaryInput v = some p) :
    runJoint files q = some ⟨v,some (makeGraph p)⟩ := by
  unfold runJoint
  rw [old]
  change some (⟨v,(ordinaryInput v).map makeGraph⟩ : JointReport) =
    some (⟨v,some (makeGraph p)⟩ : JointReport)
  simp only [src,Option.map_some]

#print axioms joint_from_actual_old_read659
end C659
