import DecodeFlow666
open Dots.I134.C665 Dots.I134.C666 Yulang.Effects Yulang.RowFlowSchemes
open Yulang.Inference (RowTerm)

def check (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def ordinary : Occurrence SourceEffect := ⟨⟨⟨"entry.yu","E"⟩,["Int"]⟩,[]⟩
def heldTwice : Occurrence SourceEffect := { ordinary with barriers := [7,7] }

def flow : Problem 3 := [(.var 0,.var 1)]
def back : Problem 3 := [(.var 1,.var 0)]
def given (i : Fin 3) : SourceEffects :=
  if i.val == 0 then [ordinary]
  else if i.val == 1 then [ordinary,heldTwice] else []

def bad (i : Fin 3) : Yulang.Effects.Row ShippedEffect :=
  if i.val == 2 then
    [⟨{ (packEffect ordinary.key) with arguments := [256] },[]⟩]
  else packRows given i

def main : IO Unit := do
  check "complete valid typed receipt and forward inclusion both pass"
    (acceptCertificate flow (packRows given))
  check "valid encodings do not turn reversed inclusion into a model"
    (validateValuation (packRows given) && !acceptCertificate back (packRows given))
  check "unused malformed UTF-8 slot passes numeric comparison alone but fails certificate"
    (modelsCheck flow bad && !acceptCertificate flow bad)
  check "decode preserves repeat barriers and row order"
    (decide (unpackRow (packRows given 1) = some [ordinary,heldTwice]))
  let p : Problem 3 := [(.var 0,.join (.var 1) (.var 2))]
  check "checking one given valuation is distinct from supporting automated synthesis"
    (acceptCertificate p (packRows given) &&
      match solve p with | .unsupported => true | .solved _ => false)
  let empty : Valuation 0 (Yulang.Effects.Row ShippedEffect) := fun i => Fin.elim0 i
  check "zero-slot empty problem is a valid empty receipt" (acceptCertificate [] empty)
