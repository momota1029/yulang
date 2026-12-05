import LoaderAgreement

open C656LoaderAgreement
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C656FramedFiles

theorem framed_blocks (path text body : String) (bs : List Block)
    (frame : text = body ++ "\n") (spell : body = "\n\n".intercalate (bs.map (·.text)))
    (notEmpty : bs ≠ [])
    (clean : ∀ atom ∈ bs.map (·.text), CleanBlock622 atom.toList)
    (placed : checkOffsetTape656 bs 0 0 = true)
    (bytes : ∀ b ∈ bs, IsOriginalBlock ⟨path,text.toUTF8⟩ b) :
    BlocksWritten ⟨path,text.toUTF8⟩ bs := by
  have utf : String.fromUTF8? text.toUTF8 = some text :=
    Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.string_from_its_own_bytes text
  have unframed : unframe text "" "\n" = some body := by
    rw [frame]
    exact trailing_lf_frames622 body
  have split : splitAll body "\n\n" = bs.map (·.text) := by
    rw [spell]
    apply split_all_good_blocks622 _ _ clean
    simpa using notEmpty
  have shape : pinnedLocate ⟨path,text.toUTF8⟩ (bs.map (·.text)) 0 0 = bs := by
    rw [layout_agrees]
    exact checked_offset_tape_layout656 _ _ _ _ placed bytes
  refine ⟨text,body,utf,unframed,?_⟩
  dsimp only
  rw [split]
  refine ⟨?_,spell,rfl,shape.symm,bytes⟩
  apply List.any_eq_false.mpr
  intro atom member empty
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,lt,len,cut⟩ := bytes b h
  have eq := congrArg ByteArray.size cut
  rw [ByteArray.size_extract,Nat.min_eq_left len] at eq
  change b.origin.hi - b.origin.lo = b.text.utf8ByteSize at eq
  have eq' := String.isEmpty_iff.mp empty
  rw [eq',String.utf8ByteSize_empty] at eq
  omega

#print axioms framed_blocks

end C656FramedFiles
