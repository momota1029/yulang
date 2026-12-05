import Lean
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def originalRaw649 (xs : List String) : String := String.intercalate "\n\n" xs ++ "\n"

def originalLayout649 (path : String) : List String → Nat → Nat → List Block
  | [],_,_ => []
  | s::ss,row,lo =>
    ⟨s,⟨path,row,lo,lo+s.utf8ByteSize⟩⟩ :: originalLayout649 path ss (row+1) (lo+s.utf8ByteSize+2)

open Lean Elab Term in
elab "locate648Internal" : term => do
  let env ← getEnv
  let xs := env.constants.toList.filter (fun (n,_) => n.toString == "_private.Yulang.GeneralDeclarativeI65I74SurfaceA2I131Loader648.0.Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.locateBlocks")
  let [(n,_)] := xs | throwError "C648 locator is not available"
  return mkConst n

private theorem original_layout_agrees649 (f : OriginalFile) (xs : List String) (row lo : Nat) :
    locate648Internal f xs row lo =
      originalLayout649 f.path xs row lo := by
  induction xs generalizing row lo with
  | nil => rfl
  | cons x xs ih =>
    change _ :: _ = _ :: _
    congr 1
    exact ih _ _

private theorem original_utf8_decodes649 (s : String) :
    String.fromUTF8? s.toUTF8 = some s := by
  change String.fromUTF8? s.toByteArray = some s
  rw [String.fromUTF8?,dite_eq_left s.isValidUTF8]
  rfl

private theorem orig_layout_windows649 (path : String) (xs : List String) (row : Nat)
    (lead : String) (positive : ∀ s ∈ xs, 0 < s.utf8ByteSize) :
    ∀ b ∈ originalLayout649 path xs row lead.utf8ByteSize,
      IsOriginalBlock ⟨path,(lead ++ originalRaw649 xs).toUTF8⟩ b := by
  induction xs generalizing lead row with
  | nil => simp [originalLayout649]
  | cons x xs ih =>
    intro b hm
    have hx := positive x List.mem_cons_self
    simp only [originalLayout649,List.mem_cons] at hm
    have front : ∃ tail, lead ++ originalRaw649 (x::xs) = lead ++ x ++ tail := by
      cases xs with
      | nil => exact ⟨"\n",by simp [originalRaw649,String.append_assoc]⟩
      | cons y ys =>
        exact ⟨"\n\n" ++ originalRaw649 (y::ys),
          by simp [originalRaw649,String.intercalate_cons_cons,String.append_assoc]⟩
    rcases hm with rfl|hm
    · obtain ⟨tail,text⟩ := front
      simp only [IsOriginalBlock,text,String.toUTF8_eq_toByteArray,String.toByteArray_append,ByteArray.size_append,
        String.size_toByteArray,true_and]
      refine ⟨by omega,by omega,?_⟩
      change ((lead.toByteArray ++ x.toByteArray) ++ tail.toByteArray).extract
        lead.toByteArray.size (lead.toByteArray.size+x.toByteArray.size) = x.toByteArray
      rw [← ByteArray.size_append,ByteArray.extract_append_size_left]
      simpa using (ByteArray.extract_append_eq_right (a:=lead.toByteArray) (b:=x.toByteArray) rfl rfl)
    · cases xs with
      | nil => simp [originalLayout649] at hm
      | cons y ys =>
        have txt : lead ++ originalRaw649 (x::y::ys) =
            (lead ++ x ++ "\n\n") ++ originalRaw649 (y::ys) := by
          simp [originalRaw649,String.intercalate_cons_cons,String.append_assoc]
        have sz : (lead ++ x ++ "\n\n").utf8ByteSize = lead.utf8ByteSize+x.utf8ByteSize+2 := by
          simp [String.utf8ByteSize_append,show "\n\n".utf8ByteSize=2 from rfl]
        rw [txt]
        apply ih (row+1) (lead++x++"\n\n") (fun s hs => positive s (List.mem_cons_of_mem x hs)) b
        rw [sz]
        exact hm

theorem read_original_canonical649 (path : String) (xs : List String) (nonempty : xs ≠ [])
    (positive : ∀ s ∈ xs, 0 < s.utf8ByteSize)
    (clean : ∀ s ∈ xs, CleanBlock622 s.toList) :
    readOriginalBlocks ⟨path,(originalRaw649 xs).toUTF8⟩ = some (originalLayout649 path xs 0 0) := by
  apply (original_blocks_exact _ _).mpr
  refine ⟨originalRaw649 xs,String.intercalate "\n\n" xs,original_utf8_decodes649 _,
    trailing_lf_frames622 _,?_⟩
  rw [split_all_good_blocks622 xs nonempty clean]
  have non : xs.any (·.isEmpty) = false := by
    rw [List.any_eq_false]
    intro s hs
    cases e : s.isEmpty
    · decide
    · have eq := String.isEmpty_iff.mp e
      subst s
      have h := positive "" hs
      contradiction
  refine ⟨non,rfl,rfl,(original_layout_agrees649 ⟨path,(originalRaw649 xs).toUTF8⟩ xs 0 0).symm,?_⟩
  simpa using orig_layout_windows649 path xs 0 "" positive

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
