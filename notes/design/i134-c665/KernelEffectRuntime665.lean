import KernelEffectCodec665

open Dots.I134.C665 Yulang.Effects

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def main : IO Unit := do
  let first : Dots.I134.C665.FamilyAddress := ⟨"first.yu","E"⟩
  let second : Dots.I134.C665.FamilyAddress := ⟨"second.yu","E"⟩
  let k : SourceEffect := ⟨first,["Int"]⟩
  let alternate : SourceEffect := ⟨first,["Bool"]⟩
  let distant : SourceEffect := ⟨second,["Int"]⟩
  let clear : Occurrence SourceEffect := ⟨k,[]⟩
  let repeated : Occurrence SourceEffect := ⟨k,[7,7]⟩
  let otherArg : Occurrence SourceEffect := ⟨alternate,[]⟩
  let otherSource : Occurrence SourceEffect := ⟨distant,[]⟩
  let row := [clear,repeated,otherArg,otherSource]
  let coded := row.map packOccurrence
  ensure "receipt roundtrip retains declared family, argument and repeated barriers"
    (decide (coded.map unpackOccurrence = row.map some))
  ensure "same spelling in distinct declaring paths cannot be captured by a foreign family"
    (decide (packEffect k ≠ packEffect distant))
  ensure "same family with different argument cannot be captured by another instance"
    (decide (packEffect k ≠ packEffect alternate))
  ensure "captured uses full key and no barriers, not just the written family name"
    (decide (captured [packEffect k] coded = [packOccurrence clear]))
  ensure "residual preserves exact occurrence order and barriers"
    (decide (residual [packEffect k] coded = [repeated,otherArg,otherSource].map packOccurrence))
  ensure "one release keeps the repeated barrier protected"
    (decide (captured [packEffect k] (release 7 [packOccurrence repeated]) = []))
  ensure "two releases remove the actual two activations"
    (decide (captured [packEffect k] (release 7 (release 7 [packOccurrence repeated])) =
      [packOccurrence clear]))
  ensure "numeric key whose argument does not decode is rejected"
    (decide (unpackEffect ⟨addressCode first,[256]⟩ = none))
