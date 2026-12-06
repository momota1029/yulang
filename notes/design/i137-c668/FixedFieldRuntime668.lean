import FixedField668
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bs (s : String) : List UInt8 := s.toUTF8.data.toList

def spec (kind : FixedNameKind) (owned rest : String) : Option (FixedNameKind × OwnedBytes) :=
  some (kind,⟨bs owned,bs rest⟩)

def plan (raw : List UInt8) : Option FixedTailPlan := do
  let (lo,hi) ← TerminalWindow.window raw
  let w : Range := ⟨lo,hi⟩
  let zones ← maskTape raw
  let zs := zones.map Zone.range
  let o ← onlyNat (openers raw w zs)
  let m ← onlyNat (scopedCandidates raw [41,46] w zs)
  fixedFieldAt raw w o m zs

def main (args : List String) : IO Unit := do
  check "radix integer eats underscore only when followed by a same-radix digit"
    (fixedName (bs "0xF_e_ (a)") == spec .integer "0xF_e" "_ (a)")
  check "failed base prefix rewinds and decimal owns only 0"
    (fixedName (bs "0b2 (a)") == spec .integer "0" "b2 (a)")
  check "decimal integer preference cannot silently borrow identifier suffix"
    (fixedName (bs "42else (a)") == spec .integer "42" "else (a)")
  check "maximal ASCII identifier can own just the first question or bang"
    (fixedName (bs "name!? (a)") == spec .identifier "name!" "? (a)")
  check "field spelling if alone is not preemptively a keyword rejection"
    (fixedName (bs "if (a)") == spec .identifier "if" " (a)" &&
      dotDecision .id true false false false == .fieldAccepted)
  check "an actual active stop would still cause Missing without converting contextual spelling globally"
    (dotDecision .id true false false true == .fieldMissing)
  check "adjacent tuple and record projections precede fixed-name recovery"
    (dotDecision .lparen true false true true == .tupleProjection &&
      dotDecision .lbrace true false true true == .recordProjection)
  check "byte proposal can include exactly one suffix mark before the horizontal argument separator"
    ((plan (bs "my x = (r).ok? (a)\n")).map FixedTailPlan.nameKind == some .identifier &&
      plan (bs "my x = (r).ok?! (a)\n") == none)
  check "radix prefix leftovers and joined digits/identifiers do not masquerade as one physical field"
    ((plan (bs "my x = (r).0x1_F (a)\n")).map FixedTailPlan.nameKind == some .integer &&
      plan (bs "my x = (r).0b2 (a)\n") == none &&
      plan (bs "my x = (r).42id (a)\n") == none)
  if args.length ≠ 1 then throw (IO.userError "exact C662 fixture directory")
  let d : System.FilePath := ⟨args.head!⟩
  let good ← IO.FS.readBinFile (d / "field-if.yu")
  let bad ← IO.FS.readBinFile (d / "field-if-with-reserved-argument.yu")
  let some g := plan good.data.toList | throw (IO.userError "fixed .if byte shape")
  let some b := plan bad.data.toList | throw (IO.userError "reserved argument positive byte shape only")
  check "two archived field-if originals both show the same fixed name byte span"
    (g.spans.field == b.spans.field && g.nameKind == .identifier && b.nameKind == .identifier)
  check "the actual reserved argument bytes, not field name, trigger the scoped local prediction"
    ((sourcePrediction bad.data.toList).isSome && sourcePrediction good.data.toList == none)
