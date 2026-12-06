import SharedRecovery672
open Dots.I137.C672.Recovery

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def exercise (label : String) (sites : List Site) (p : Option Projection)
    (expected : List (Option Bool)) (calls : Nat) : IO Unit := do
  let counter ← IO.mkRef (0 : Nat)
  let verdict ← acquireIfNeeded 41 sites (do counter.modify (·+1); pure p)
  let c ← counter.get
  must label (verdict == expected && c == calls)

def main : IO Unit := do
  let sites : List Site := [⟨3,⟨1145,1202⟩⟩,⟨7,⟨900,930⟩⟩,⟨9,⟨300,324⟩⟩]
  let oldRecordedOffsets : List Recovery := [⟨none,⟨1192,1192⟩⟩,⟨none,⟨1196,1196⟩⟩]
  exercise "one vector with reported C651 positions and synthetic sibling sites is read once"
    sites (some ⟨41,oldRecordedOffsets⟩) [some false,some true,some true] 1
  exercise "labelled recovery outside the physical window still blocks its exact owner"
    sites (some ⟨41,oldRecordedOffsets ++ [⟨some 7,⟨930,932⟩⟩]⟩)
    [some false,some false,some true] 1
  exercise "half-open positive span only touching endpoint is not a zero-width recovery"
    sites (some ⟨41,[⟨none,⟨1202,1204⟩⟩,⟨none,⟨320,324⟩⟩]⟩) [some true,some true,some false] 1
  exercise "zero-width mark at either bound is interfering even without owner label"
    sites (some ⟨41,[⟨none,⟨1202,1202⟩⟩,⟨none,⟨900,900⟩⟩]⟩) [some false,some false,some true] 1
  exercise "a successful empty projection is a current witness for each clean site"
    sites (some ⟨41,[]⟩) [some true,some true,some true] 1
  exercise "foreign parse identity cannot fill even an empty projection"
    sites (some ⟨42,[]⟩) [none,none,none] 1
  exercise "unavailable walk is not empty success or witnessed failure"
    sites none [none,none,none] 1
  exercise "no sites consume no projection" [] (some ⟨41,[]⟩) [] 0
