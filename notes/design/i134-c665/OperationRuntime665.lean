import OperationReceipt665
open Dots.I134.C665 Yulang.Effects

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def main : IO Unit := do
  let f : FamilyAddress := ⟨"entry.yu","E"⟩
  let a : SourceOperation := ⟨f,"o",["Int"]⟩
  let b : SourceOperation := ⟨f,"other",["Int"]⟩
  let ao : Occurrence SourceOperation := ⟨a,[]⟩
  let bo : Occurrence SourceOperation := ⟨b,[]⟩
  let ap : Occurrence SourceOperation := ⟨a,[4]⟩
  let coded := [ao,bo,ap].map packOpOccurrence
  ensure "two operations have the same reported family but different request keys"
    (decide ((packOp a).toEffectKey = (packOp b).toEffectKey ∧ packOp a ≠ packOp b))
  ensure "handling only o leaves a distinct operation and the protected o"
    (decide (residual [packOp a] coded = [bo,ap].map packOpOccurrence))
  ensure "handling every listed operation does not erase a protected activation"
    (decide (residual [packOp a,packOp b] coded = [packOpOccurrence ap]))
  ensure "malformed operation spelling does not silently become a family call"
    (decide (unpackOp ⟨addressCode f,256,(packOp a).arguments⟩ = none))
