import CertificateSet666
open Dots.I134.C665 Dots.I134.C666 Yulang.Effects Yulang.RowFlowSchemes

def check (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def ordinary : Occurrence SourceEffect := ⟨⟨⟨"entry.yu","E"⟩,["Int"]⟩,[]⟩
def alternate : Occurrence SourceEffect :=
  { ordinary with key := ⟨⟨"shadow.yu","E"⟩,["Int"]⟩ }
def held : Occurrence SourceEffect := { ordinary with barriers := [7,9] }
def heldReverse : Occurrence SourceEffect := { ordinary with barriers := [9,7] }

def emit (l r : SourceEffects) : Valuation 2 CodeRow :=
  fun i => (if i.val == 0 then l else r).map packOccurrence

def flow : Problem 2 := [(.var 0,.var 1)]

def main : IO Unit := do
  let long := emit [ordinary,ordinary,held] [held,ordinary,alternate,alternate]
  let small := emit [held,ordinary] [alternate,ordinary,held]
  check "source row order and exact duplicates do not change certification"
    (acceptCertificate flow long && acceptCertificate flow small)
  check "the exact decoded source receipt still differs in order and multiplicity"
    (decide (unpackRow (long 0) ≠ unpackRow (small 0)))
  check "same family and arguments at another path are not the required occurrence"
    (!acceptCertificate flow (emit [ordinary] [alternate]))
  check "the same family and arguments without barriers do not cover a held occurrence"
    (!acceptCertificate flow (emit [held] [ordinary]))
  check "barrier order is part of the exact coded occurrence"
    (!acceptCertificate flow (emit [held] [heldReverse]))
  let bad : Occurrence ShippedEffect :=
    ⟨{ (packEffect ordinary.key) with arguments := [256] },[]⟩
  let faulty : Valuation 2 CodeRow :=
    fun i => if i.val == 0 then [] else [bad,bad,packOccurrence ordinary]
  check "exact deduplication cannot hide an unused invalid coded occurrence"
    (modelsCheck [] faulty && !acceptCertificate [] (fun i => (faulty i).eraseDups))
