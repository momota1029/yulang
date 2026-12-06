import ExactFieldBridge668
open Dots.I137.C668 Dots.I137.C667.Mask

def hexPair : List Char → Option (List UInt8)
  | [] => some []
  | a::b::tail => do
    let p ← Char.toNat <$> some a
    let q ← Char.toNat <$> some b
    let u ← value (UInt8.ofNat p)
    let v ← value (UInt8.ofNat q)
    let r ← hexPair tail
    return UInt8.ofNat (u*16+v)::r
  | _ => none

def coordinates (s : String) : Option (List Nat) := (s.splitOn ",").mapM String.toNat?

def zoneLine (z : Zone) : String :=
  let k := if z.kind == .quote then "q" else "b"
  s!"{k}:{z.range.lo}:{z.range.hi}"

def process (line : String) : IO Bool := do
  let [tag,hex,expected,zs] := line.splitOn "\t" | throw (IO.userError "bad fixture line")
  let some raw := hexPair hex.toList | throw (IO.userError s!"bad fixture bytes {tag}")
  if expected == "none" then
    if (fixedSourcePlan raw).isNone then return false
    throw (IO.userError s!"unexpected physical plan {tag}: {repr (fixedSourcePlan raw)}")
  else
    let some coords := coordinates expected | throw (IO.userError s!"bad expected cut {tag}")
    let some p := fixedSourcePlan raw | throw (IO.userError s!"missing physical plan {tag}")
    let some marks := maskTape raw | throw (IO.userError s!"missing mask list {tag}")
    let actual := [p.window.lo,p.proposal.spans.receiver.lo,p.proposal.spans.receiver.hi,
      p.proposal.spans.field.hi,p.proposal.spans.argument.lo,p.window.hi]
    if actual != coords || p.proposal.spans.field.lo != p.proposal.spans.receiver.hi ||
      p.proposal.spans.argument.hi != p.window.hi then
      throw (IO.userError s!"bad cut {tag}: {repr actual} expected {repr coords}")
    if String.intercalate "," (marks.map zoneLine) != zs then
      throw (IO.userError s!"bad opaque ownership {tag}")
    return true

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply generated case file")
  let rows ← IO.FS.lines ⟨path⟩
  let mut yes := 0
  let mut no := 0
  for r in rows do
    if ← process r then yes := yes+1 else no := no+1
  if yes != 4096 || no != 512 then throw (IO.userError s!"unexpected counts {yes} / {no}")
  IO.println s!"PASS independent assembled UTF-8 byte ranges and typed masks: {yes} positives, {no} negative scope controls"
