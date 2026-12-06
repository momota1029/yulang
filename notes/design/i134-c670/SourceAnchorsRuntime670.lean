import SourceAnchors670
open Dots.I134.C670 Dots.I134.C668 Dots.I134.C667
open Dots.I137.C669 Dots.I137.C667.Mask Yulang.Effects Yulang.RowFlowSchemes

def bs (s : String) : Bytes := s.toUTF8.data.toList

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

def main : IO Unit := do
  let f := bs "flip"
  let coin := builtOperation f (bs "coin")
  let toss := builtOperation f (bs "toss")
  let raw := bs "flip::coin()\ntrue"
  let op : Range := ⟨0,(bs "flip::coin()").length⟩
  let pureSpan : Range := ⟨op.hi+1,raw.length⟩
  let pair : Problem 2 := [(.var 0,.var 1)]
  let displayed : Fin 2 → Row DisplayedFamily := fun _ => [familyOccurrence coin]
  let pureView : Fin 2 → Row DisplayedFamily := fun _ => []
  let waiting : Fin 2 → Option Range := fun i => if i = 0 then some op else none
  let denied : Fin 2 → Option Range := fun i => if i = 0 then some op else some pureSpan
  check "one explicit authored nonempty request flows to an unbound endpoint in the existing solver"
    (authoredRowCheck pair [coin,toss] displayed raw [coin.key,toss.key] waiting)
  check "an explicit pure body is an exact empty anchor, not an unconstrained endpoint"
    (!authoredRowCheck pair [coin,toss] displayed raw [coin.key,toss.key] denied &&
      oneSourceAnchor raw [coin.key] (some pureSpan) == some (some []) &&
      oneSourceAnchor raw [coin.key] none == some none)
  check "family conversion cannot make a substituted operation available in the palette or among declared keys"
    (!authoredRowCheck pair [toss] displayed raw [toss.key] waiting &&
      !authoredRowCheck pair [toss] displayed raw [coin.key] waiting)
  let bad : Fin 2 → Option Range := fun i => if i = 0 then some ⟨0,op.hi-1⟩ else none
  check "a present malformed original body cannot be silently read as an absent anchor"
    ((boundedAnchors raw [coin.key] bad).isNone &&
      !authoredRowCheck pair [coin] displayed raw [coin.key] bad)
  check "two genuine pure anchors keep the empty display despite declared operations"
    (authoredRowCheck pair [coin] pureView raw [coin.key] (fun _ => some pureSpan))
  let unsupported : Problem 2 := [(.var 0,.join (.var 0) (.var 1))]
  check "an unsupported constraint is not rescued by successful original body extraction"
    (!authoredRowCheck unsupported [coin] displayed raw [coin.key] waiting)
