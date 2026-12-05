import Yulang.GeneralDeclarativeI65I74SurfaceA2I134RetainedStaging656

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653

/-- Byte layout of nonempty original blocks separated by a blank line.
This arithmetic definition does not decode an input file. -/
def authoredChunkLayout656 (path : String) : List String → Nat → Nat → List Block
  | [],_,_ => []
  | text :: rest,row,lo =>
    let hi := lo+text.utf8ByteSize
    ⟨text,⟨path,row,lo,hi⟩⟩ :: authoredChunkLayout656 path rest (row+1) (hi+2)

theorem authored_chunk_slice656 (name whole pre tok post : String) (row : Nat)
    (cut : whole = pre ++ (tok ++ post)) (positive : 0 < tok.utf8ByteSize) :
    sliceWritten ⟨name,whole.toUTF8⟩
      ⟨name,row,pre.utf8ByteSize,pre.utf8ByteSize+tok.utf8ByteSize⟩ tok := by
  change name = name ∧ _ ∧ _ ∧ _
  have sizes : whole.utf8ByteSize =
      pre.utf8ByteSize + (tok.utf8ByteSize + post.utf8ByteSize) := by
    rw [cut,String.utf8ByteSize_append,String.utf8ByteSize_append]
  refine ⟨rfl,?_,?_,?_⟩
  · change pre.utf8ByteSize < pre.utf8ByteSize + tok.utf8ByteSize
    omega
  · change pre.utf8ByteSize+tok.utf8ByteSize ≤ whole.utf8ByteSize
    omega
  · change whole.toByteArray.extract pre.toByteArray.size
        (pre.toByteArray.size+tok.toByteArray.size) = tok.toByteArray
    rw [cut,String.toByteArray_append (s := pre),String.toByteArray_append (s := tok)]
    exact (ByteArray.extract_append_size_add (a := pre.toByteArray) (i := 0)).trans
      (ByteArray.extract_append_eq_left rfl)

theorem layout_all_original656 (path whole : String) (xs : List String) (row : Nat)
    (pref suffix : String)
    (frame : whole = pref ++ ("\n\n".intercalate xs ++ suffix))
    (nonempty : ∀ t ∈ xs, 0 < t.utf8ByteSize) :
    ∀ b ∈ authoredChunkLayout656 path xs row pref.utf8ByteSize,
      IsOriginalBlock ⟨path,whole.toUTF8⟩ b := by
  induction xs generalizing row pref with
  | nil => simp [authoredChunkLayout656]
  | cons text rest ih =>
    intro b mem
    simp only [authoredChunkLayout656,List.mem_cons] at mem
    have positive : 0 < text.utf8ByteSize := nonempty text List.mem_cons_self
    cases rest with
    | nil =>
      rcases mem with rfl | bad
      · exact authored_chunk_slice656 path whole pref text suffix row
          (by simpa using frame) positive
      · contradiction
    | cons y ys =>
      have frame' : whole = pref ++ (text ++ ("\n\n" ++
          ("\n\n".intercalate (y::ys) ++ suffix))) := by
        simpa [String.intercalate_cons_cons,String.append_assoc] using frame
      rcases mem with rfl | more
      · exact authored_chunk_slice656 path whole pref text
          ("\n\n" ++ ("\n\n".intercalate (y::ys) ++ suffix)) row frame' positive
      · let pre := pref ++ text ++ "\n\n"
        have layoutPos : pre.utf8ByteSize = pref.utf8ByteSize + text.utf8ByteSize + 2 := by
          simp only [pre,String.utf8ByteSize_append]
          rfl
        have frameNext : whole = pre ++ ("\n\n".intercalate (y::ys) ++ suffix) := by
          simpa [pre,String.append_assoc] using frame'
        exact ih _ pre frameNext (fun z h => nonempty z (List.mem_cons_of_mem _ h)) b
          (by simpa only [layoutPos] using more)

theorem layout_spans_dont_overlap_adjacent656 (path : String) (xs : List String) (row lo : Nat)
    (two : b₁ :: b₂ :: tail = authoredChunkLayout656 path xs row lo) :
    b₁.origin.path = b₂.origin.path ∧ b₁.origin.row+1 = b₂.origin.row ∧
      b₁.origin.hi+2 = b₂.origin.lo := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => cases two
    | cons y ys =>
      simp only [authoredChunkLayout656,List.cons.injEq] at two
      exact ⟨congrArg (·.origin.path) two.1 |>.trans
          (congrArg (·.origin.path) two.2.1).symm,
        by rw [two.1,two.2.1],
        by rw [two.1,two.2.1]⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
