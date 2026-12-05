import RawByteSplit658

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658Raw
set_option maxRecDepth 38000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 20000000
attribute [local cbv_eval] String.contains_char_eq

theorem prefix_slice (lo hi : Nat) (h : hi ≤ 543) :
    entryFile.bytes.extract lo hi = C656OrdinaryData.entryFile.bytes.extract lo hi := by
  rw [bytes,old_bytes,ByteArray.extract_append,ByteArray.extract_append,prefix_length]
  have endZero : hi - 543 = 0 := Nat.sub_eq_zero_of_le h
  rw [endZero]
  have empty (p : ByteArray) : p.extract (lo - 543) 0 = ByteArray.empty := by
    apply ByteArray.extract_eq_empty_iff.mpr
    omega
  rw [empty,empty]

theorem prefix_cut {site : FileSite} {body : String}
    (old : sliceWritten C656OrdinaryData.entryFile site body) (hi : site.hi ≤ 543) :
    sliceWritten entryFile site body := by
  obtain ⟨path,lo,_,eq⟩ := old
  exact ⟨path,lo,by rw [length]; omega,(prefix_slice _ _ hi).trans eq⟩


#print axioms prefix_slice
end C658Raw
