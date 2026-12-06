import OccurrenceCoordinates666
open Dots.I137.C666.Coordinate

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def main : IO Unit := do
  let m := u32Modulus
  ensure "bounded nested path preserves every child coordinate and record counter"
    (emitCoordinate 12 [4,9] 3 == some ⟨12,13,[4,9,3]⟩)
  ensure "a maximal final child coordinate is still representable"
    (observationPath [4] (m-1) == some [4,m-1])
  ensure "an out-of-range final child fails even with spare record budget"
    (emitCoordinate 12 [4,9] m == none)
  ensure "a maximal incoming record counter fails despite a representable child"
    (emitCoordinate (m-1) [4,9] 3 == none)
  ensure "the previous counter can reserve the final counter value"
    (emitCoordinate (m-2) [4,9] 3 == some ⟨m-2,m-1,[4,9,3]⟩)
  ensure "wide natural arithmetic contrasts cast ancestor and checked final child"
    (castAncestor (m+1) == castAncestor 1 && checkedChild (m+1) == none)
  ensure "synthetic omitted ancestor bound loses uniqueness, although final child is checked"
    (observationPath [1] 3 == observationPath [m+1] 3)
  ensure "different bounded parents and suffix coordinates do not collapse"
    (observationPath [1,2] 3 != observationPath [1] 3 &&
      observationPath [1,2] 3 != observationPath [1,2] 4)
