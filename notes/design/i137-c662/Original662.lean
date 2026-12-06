import Predict662
import Literal661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Header662 I137Terminal661 I137Observer662

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private theorem prefixWritten662 : WrittenSeal I137Prefix661.originalBefore661.toList := by
  obtain ⟨rest,old⟩ : ∃ rs : List String, I137Prefix661.oldBodyBlocks661 =
      "mod winner;" :: "mod spare;" :: rs :=
    ⟨I137Prefix661.oldBodyBlocks661.drop 2,rfl⟩
  rw [I137Prefix661.prefix_as_blocks661,old,String.intercalate_cons_cons]
  simp only [String.append_assoc,String.toList_append]
  exact ⟨'w',['i','n','n','e','r'],_,by decide,by decide,rfl⟩

theorem exact_original_seal662 : SealedInput I136.auditFiles651 I136.auditSite651 := by
  exact ⟨I136.auditPack651,I136.audit_original_static_written651.1,
    I137Prefix661.originalBefore661,I137Terminal661.auditedCallLine661,
    exact_original_slices661,prefixWritten662⟩

theorem original662_checked :
    checkSealed662 I136.auditFiles651 I136.auditSite651
      (.staticRejected [I136.auditFault651]) = true := by
  apply (diagnostic_exact662 _ _ _).mpr
  exact (diagnostic_seal_same_source _ _ _).mpr
    ⟨(diagnostic_written_iff _ _ _).mp exact_original_diagnostic661,exact_original_seal662⟩

/-- Apply the new original-byte prediction to the exact archived
source, without one enormous reducibility calculation on the bundle.
The numerical three child ranges are checked in Runtime662 and their
archived specifications are independently proved in ExampleWindows661. -/
theorem original662_expected :
    ∃ x, predict662 I136.auditFiles651 I136.auditSite651 = some x ∧
      Predicted662 I136.auditFiles651 I136.auditSite651 x := by
  have atSite : OccurrenceWritten I136.auditFiles651 I136.auditSite651 :=
    ⟨I136.auditPack651,I136.audit_original_static_written651.1,expects_original_source661⟩
  obtain ⟨x,h⟩ := (predict_iff_sealed_occurrence _ _).mpr ⟨atSite,exact_original_seal662⟩
  exact ⟨x,h,predict_has_original_windows h⟩

#print axioms exact_original_seal662
#print axioms original662_checked
#print axioms original662_expected

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
