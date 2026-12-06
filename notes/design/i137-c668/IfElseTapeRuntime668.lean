import IfElseTape668
open Dots.I137.C668 Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bs (s : String) : List UInt8 := s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  if args.length ≠ 2 then throw (IO.userError "exact quoted fixture and archived control directory")
  let d : System.FilePath := ⟨args[1]!⟩
  let bad ← IO.FS.readBinFile (d / "reserved-argument.yu")
  let good ← IO.FS.readBinFile (d / "extra-space.yu")
  let noCall ← IO.FS.readBinFile (d / "no-call.yu")
  check "actual archived malformed argument predicts the two historical positions, not an observed parse"
    (sourcePrediction bad.data.toList == some (⟨.condition,1192⟩,⟨.elseBody,1196⟩))
  check "unrelated real positive and no-call inputs are not diagnosed by this local signature"
    (sourcePrediction good.data.toList == none && sourcePrediction noCall.data.toList == none)
  check "leading, internal and trailing horizontal widths shift coordinates"
    (predictSlots 100 (bs "( \tif\t  else  )") == some (⟨.condition,108⟩,⟨.elseBody,114⟩))
  check "required word separator cannot be inferred from a keyword prefix"
    (predictSlots 0 (bs "(ifelse)") == none && predictSlots 0 (bs "(iffy else)") == none)
  check "a supplied else body and nonhorizontal gap are left unclassified"
    (predictSlots 0 (bs "(if else x)") == none && predictSlots 0 (bs "(if\nelse)") == none)
  check "quoted spelling is not an actual two-word argument"
    (predictSlots 0 (bs "(\"if else\")") == none)
  let dotted := bs "my x = (r).if (if else)\n"
  let plain := bs "my x = (r).go (if else)\n"
  check "changing same-width field spelling does not change argument-only local prediction"
    ((sourcePrediction dotted).isSome && sourcePrediction dotted == sourcePrediction plain)
