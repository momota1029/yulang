import FallbackReplay657
import FallbackMember657
import FallbackMemberInput657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C657Fallback
set_option maxRecDepth 38000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def exactMember : LiteralMember654 := ⟨⟨"v",⟨"h.yu",0,39,40⟩⟩,"",⟨"h.yu",0,45,47⟩,false⟩

theorem fallback_member_read_from_actual_files657 :
    readClosedFallbackMember657 files q = some exactMember := by
  have picked : unique ((binaryStaticImpls actualStatic.methods).filter fun m =>
      readClosedFallbackHead exactRoot m == some rowHead) = some actualBindings := by cbv
  have body : selectLiteralMember files exactRoot ⟨rowHead,[],actualBindings⟩ actualStatic.terminal.parts.method =
      some exactMember := by cbv
  simp only [readClosedFallbackMember657,Option.bind_eq_bind,Option.bind_some,
    fallback_from_actual_files657.1,exact_front_read,actualFront,exact_static_read,picked,body]

theorem fallback_member_written_from_actual_files657 :
    ClosedFallbackMemberWritten657 files q exactMember :=
  (closed_fallback_member_exact657 _ _ _).mp fallback_member_read_from_actual_files657

#print axioms fallback_member_read_from_actual_files657
#print axioms fallback_member_written_from_actual_files657
end C657Fallback
