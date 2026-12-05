import OrdinaryBytes

open C656OrdinaryData C656OrdinaryBytes
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I133

namespace C656OrdinaryReady
set_option maxRecDepth 24000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 14000000
attribute [local cbv_eval] String.contains_char_eq

def method : NameWindow := ⟨"v",⟨"h.yu",0,39,40⟩⟩
def literal : LiteralMember654 := ⟨method,"",⟨"h.yu",0,45,47⟩,false⟩
def ePort : FileSite := ⟨"e.yu",15,551,559⟩
def hPort : FileSite := ⟨"h.yu",0,11,20⟩

theorem entry_window {s : FileSite} {t : String} (w : sliceWritten entryFile s t) :
    WindowInOriginal bundle t.toUTF8 s := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  refine ⟨entryFile,?_,lo,hi,bytes⟩
  rw [path]
  rfl

theorem child_window {s : FileSite} {t : String} (w : sliceWritten childFile s t) :
    WindowInOriginal bundle t.toUTF8 s := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  refine ⟨childFile,?_,lo,hi,bytes⟩
  rw [path]
  rfl

theorem literal_authored : LiteralAtWritten bundle method false literal := by
  refine ⟨rfl,rfl,?_,?_,rfl,?_,childFile,"\"\"\n","\"\"",rfl,by cbv,by cbv,by cbv,rfl⟩
  · exact child_window (child_cut 0 39 40 "v" (by decide) (by decide) (by cbv))
  · exact child_window (child_cut 0 40 45 " y = " (by decide) (by decide) (by cbv))
  · exact child_window (child_cut 0 45 47 "\"\"" (by decide) (by decide) (by cbv))


#print axioms literal_authored
end C656OrdinaryReady
