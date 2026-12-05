import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Occurrence656

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

/-- This certificate reader checks only finite ordinal and byte-offset
arithmetic. The separate original-byte premise is what pins every
record's text and prevents an offset schedule from fabricating a block. -/
def checkOffsetTape656 : List Block → Nat → Nat → Bool
  | [],_,_ => true
  | b::bs,row,lo =>
    b.origin.row == row && b.origin.lo == lo &&
      checkOffsetTape656 bs (row+1) (b.origin.hi+2)

theorem original_chunk_width656 {file : OriginalFile} {b : Block} (w : IsOriginalBlock file b) :
    b.origin.hi = b.origin.lo + b.text.utf8ByteSize := by
  obtain ⟨_,positive,inFile,bytes⟩ := w
  have w := congrArg ByteArray.size bytes
  rw [ByteArray.size_extract,Nat.min_eq_left inFile] at w
  change b.origin.hi - b.origin.lo = b.text.utf8ByteSize at w
  omega

theorem checked_offset_tape_layout656 (file : OriginalFile) (bs : List Block) (row lo : Nat)
    (offsets : checkOffsetTape656 bs row lo = true)
    (reads : ∀ b ∈ bs, IsOriginalBlock file b) :
    authoredChunkLayout656 file.path (bs.map (·.text)) row lo = bs := by
  induction bs generalizing row lo with
  | nil => rfl
  | cons b bs ih =>
    simp only [checkOffsetTape656,Bool.and_eq_true,beq_iff_eq] at offsets
    obtain ⟨⟨atRow,atLo⟩,more⟩ := offsets
    have ow := reads b List.mem_cons_self
    have len := original_chunk_width656 ow
    have tail := ih (row+1) (b.origin.hi+2) more (fun b h => reads b (List.mem_cons_of_mem _ h))
    have atHi : b.origin.hi = lo+b.text.utf8ByteSize := len.trans (by rw [atLo])
    rw [atHi] at tail
    have head : (⟨b.text,⟨file.path,row,lo,lo+b.text.utf8ByteSize⟩⟩ : Block) = b := by
      cases b with
      | mk t old =>
        cases old with
        | mk path i a z =>
          have r := ow.1
          simp only at r atRow atLo atHi
          cases r
          cases atRow
          cases atLo
          cases atHi
          rfl
    simp only [List.map_cons,authoredChunkLayout656,head,tail]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
