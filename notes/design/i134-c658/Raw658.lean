import RawPrefix658

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658Raw
set_option maxRecDepth 38000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 20000000
attribute [local cbv_eval] String.contains_char_eq

theorem suffix_extract (lo hi : Nat) (h : 543 ≤ lo) (hh : lo ≤ hi) :
    entryFile.bytes.extract lo hi = rawTail.extract (lo-543) (hi-543) := by
  have a : lo = 543 + (lo - 543) := by omega
  have b : hi = 543 + (hi - 543) := by omega
  calc
    entryFile.bytes.extract lo hi =
        (rawPrefix ++ rawTail).extract (543 + (lo-543)) (543 + (hi-543)) :=
      by rw [bytes]; exact (congrArg (fun l => (rawPrefix ++ rawTail).extract l hi) a).trans (congrArg (fun r => (rawPrefix ++ rawTail).extract (543 + (lo-543)) r) b)
    _ = rawTail.extract (lo-543) (hi-543) :=
      ByteArray.extract_append_size_add' prefix_length.symm

theorem suffix_cut (r lo hi : Nat) (s : String) (start : 543 ≤ lo) (lt : lo < hi) (lim : hi ≤ 574)
    (eq : rawTail.extract (lo - 543) (hi - 543) = s.toUTF8) :
    sliceWritten entryFile ⟨"e.yu",r,lo,hi⟩ s := by
  exact ⟨rfl,lt,length.symm ▸ lim,(suffix_extract lo hi start (Nat.le_of_lt lt)).trans eq⟩

theorem body_window : sliceWritten entryFile tailBlock.origin tailBlock.text := by
  have early : earlyText.toUTF8.size = 524 := by decide
  have base : rawPrefix = earlyText.toUTF8 ++ releaseLine.toUTF8 := rfl
  have eq : entryFile.bytes.extract 524 573 = tailBlock.text.toUTF8 := by
    rw [bytes,base,ByteArray.append_assoc]
    change (earlyText.toUTF8 ++ (releaseLine.toUTF8 ++ rawTail)).extract (524+0) (524+49) =
      tailBlock.text.toUTF8
    rw [ByteArray.extract_append_size_add' early.symm]
    cbv
  exact ⟨rfl,by decide,by rw [length]; decide,eq⟩

theorem last_window : sliceWritten entryFile finalBlock.origin finalBlock.text :=
  suffix_cut 15 543 573 finalBlock.text (by decide) (by decide) (by decide) (by cbv)

theorem child_same : childFile = C657Fallback.child := rfl

#print axioms bytes
#print axioms prefix_slice
#print axioms last_window
end C658Raw
