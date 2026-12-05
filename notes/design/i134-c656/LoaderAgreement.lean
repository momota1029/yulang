import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OffsetTape656

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C656LoaderAgreement
open Lean Elab Term

-- Pin precisely the private location routine that occurs in the imported
-- BlocksWritten signature. These macros introduce only existing kernel
-- constants, and no proof, reduction oracle or new axiom.
private def routineName : Name :=
  ("Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.locateBlocks".splitOn ".").foldl
    Name.str (Name.num (`_private.Yulang.GeneralDeclarativeI65I74SurfaceA2I131Loader648) 0)

elab "oldBlockLocations656" : term => pure (mkConst routineName)

def pinnedLocate : OriginalFile → List String → Nat → Nat → List Block :=
  oldBlockLocations656

theorem layout_agrees (file : OriginalFile) (atoms : List String) (row lo : Nat) :
    pinnedLocate file atoms row lo = authoredChunkLayout656 file.path atoms row lo := by
  induction atoms generalizing row lo with
  | nil => rfl
  | cons t ts ih =>
    let endpoint := lo+t.utf8ByteSize
    let b : Block := ⟨t,⟨file.path,row,lo,endpoint⟩⟩
    change b :: pinnedLocate file ts (row+1) (endpoint+2) =
      b :: authoredChunkLayout656 file.path ts (row+1) (endpoint+2)
    exact congrArg (b :: ·) (ih _ _)

#print axioms layout_agrees

end C656LoaderAgreement
