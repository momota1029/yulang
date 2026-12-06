import MaskSet667
open Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def main : IO Unit := do
  let sep : List UInt8 := [41,46,32,41,46,32,41,46]
  let needle : List UInt8 := [41,46]
  let a : Range := ⟨0,2⟩
  let b : Range := ⟨3,5⟩
  check "with no masks all exact raw candidates are retained"
    (clearCandidates sep needle [] == [0,3,6])
  check "two separated masks remove their matches but preserve the last"
    (clearCandidates sep needle [a,b] == [6])
  check "mask order and exact repeats do not change matching candidates"
    (clearCandidates sep needle [a,b,a] == clearCandidates sep needle [b,a])
  check "a nonempty candidate crossing adjacent certified ranges is not licensed"
    (!clearFor [⟨0,1⟩,⟨1,3⟩] ⟨0,2⟩)
  check "the same crossing candidate is not fully inside either owner"
    (classify ⟨0,1⟩ ⟨0,2⟩ == .crossing && classify ⟨1,3⟩ ⟨0,2⟩ == .crossing)
  check "a candidate exactly adjacent to both masks is outside each"
    (clearFor [⟨0,2⟩,⟨4,6⟩] ⟨2,4⟩)
  check "enlarging a mask can remove a formerly available candidate"
    (clearCandidates sep needle [⟨0,5⟩] == [6] &&
      clearCandidates sep needle [⟨0,7⟩] == [])
  check "a crossing positive candidate cannot survive by avoiding token starts"
    (clearCandidates [41,46,41,46] needle [⟨1,2⟩] == [2])
