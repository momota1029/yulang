import FlowReceipt666

namespace Dots.I134.C666.Runtime
open Dots.I134.C665 Dots.I134.C666 Yulang.Effects Yulang.RowFlowSchemes
open Yulang.Inference (RowTerm)

def check (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def rawKey : SourceEffect := ⟨⟨"entry.yu","E"⟩,["Int"]⟩
def elsewhere : SourceEffect := ⟨⟨"other.yu","E"⟩,["Int"]⟩
def free : Occurrence SourceEffect := ⟨rawKey,[]⟩
def protectedHere : Occurrence SourceEffect := ⟨rawKey,[7,7]⟩
def independentOcc : Occurrence SourceEffect := ⟨elsewhere,[]⟩

def seed (i : Fin 3) : SourceEffects :=
  if i.val = 0 then [free] else if i.val = 1 then [protectedHere] else [independentOcc]

def forward : Problem 3 := [(.var 0,.var 1)]
def forcePure : Problem 3 := [(.var 0,.var 1),(.var 1,.empty)]
def outside : Problem 3 := [(.var 0,.join (.var 1) (.var 2))]

def main : IO Unit := do
  let .solved sch := solve forward | throw <| IO.userError "forward unsupported"
  let a := instantiate (rowAlgebra SourceEffect) sch seed
  let b := instantiate (rowAlgebra ShippedEffect) sch (packRows seed)
  check "same solved scheme and exact receipt at every slot"
    ((List.finRange 3).all (fun x => decide (b x = (a x).map packOccurrence)))
  check "forward edge carries the lower key into the upper, alongside distinct barriers"
    (decide (free ∈ a 0 ∧ free ∈ a 1 ∧ protectedHere ∉ a 0 ∧ protectedHere ∈ a 1))
  check "unrelated slot preserves its nonempty valuation and exact declaring path"
    (decide (independentOcc ∈ a 2 ∧ free ∉ a 2 ∧ packOccurrence independentOcc ∈ b 2))
  let .solved pure := solve forcePure | throw <| IO.userError "force-pure unsupported"
  let c := instantiate (rowAlgebra ShippedEffect) pure (packRows seed)
  check "flow to a required empty row forces precisely the two connected slots to empty"
    (decide (c 0 = [] ∧ c 1 = [] ∧ packOccurrence independentOcc ∈ c 2))
  check "right-hand join remains an unsupported solver shape, not a new reject rule"
    (match solve outside with | .unsupported => true | .solved _ => false)
  let x := [free,protectedHere,free]
  let y := [protectedHere,free]
  check "mutual membership equivalence is not equality of list presentations"
    (x.all y.contains && y.all x.contains && decide (x ≠ y))
end Dots.I134.C666.Runtime

def main : IO Unit := Dots.I134.C666.Runtime.main
