import Static658
import ProducerEvidence658
import OrdinaryPrelude

open C658Raw C656ProducePacket C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658Source
set_option maxRecDepth 36000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def stub : WrittenReleaseStub := ⟨src.recursion,src.producer,(atBlock 13).origin⟩

theorem stub_written : ReleaseStubWritten root stub := by
  refine ⟨atBlock 14,atBlock 13,(root.core.dropLast.dropLast).reverse,
    "my a = [e::t].p ()",finalBlock.text,rfl,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · cbv
  · cbv
  · cbv

theorem stub_read : readReleaseStub root = some stub :=
  (release_stub_exact _ _).mpr stub_written

theorem prelude_written :
    UpperPreludeWritten655 row (prefixBeforeRelease root) C656OrdinaryPrelude.lexical := by
  change UpperPreludeWritten655 row
    [atBlock 1,atBlock 2,atBlock 3,atBlock 4,atBlock 5,atBlock 6,atBlock 7,atBlock 8,
      atBlock 9,atBlock 10,atBlock 11,atBlock 12] C656OrdinaryPrelude.lexical
  exact .keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) .nil)))))))))))

theorem prelude_read :
    readUpperPrelude655 row (prefixBeforeRelease root) = some C656OrdinaryPrelude.lexical :=
  (upper_prelude_exact655 _ _ _).mpr prelude_written

theorem producer_input : producerView655 term stub C656OrdinaryPrelude.lexical = src := rfl

theorem actual_producer658 :
    ∃ g : GroundRelease,
      AuthoredProducerAt files q ⟨C656OrdinaryPrelude.lexical,src,pick,g⟩ ∧
      readUpperProducer655 root term row = some ⟨C656OrdinaryPrelude.lexical,src,pick,g⟩ := by
  obtain ⟨g,read,owner,ann⟩ := producer_exists
  have actual : readUpperProducer655 root term row = some ⟨C656OrdinaryPrelude.lexical,src,pick,g⟩ := by
    simp [readUpperProducer655,stub_read,prelude_read,producer_input,chosen_projection,read,owner,ann]
  exact ⟨g,⟨front,staticPacket,row,front_seen,
    (upper_static_exact655 _ _ _ _).mp static_read,row_written,
    (upper_producer_exact655 _ _ _ _).mp actual⟩,actual⟩

#print axioms prelude_written
#print axioms actual_producer658
end C658Source
