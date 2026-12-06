import ArgSite669

open Dots.I137.C669 Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

def bs (s : String) := s.toUTF8.data.toList

def qpath : TinyArgument :=
  .expression (.atom (.qualified (bs "cobalt") (bs "blue")))

def windExpr : TinyExpr :=
  .apply (.bare (bs "wind")) (.bare (bs "released"))

def synthetic (path : String) (raw : Bytes) (p : FieldPacket) :
    OriginalWindowGuard.Observation :=
  let w : OwnerShape.Span := ⟨p.window.lo,p.window.hi⟩
  let t := p.proposal.spans
  let r : OwnerShape.Span := ⟨t.receiver.lo,t.receiver.hi⟩
  let f : OwnerShape.Span := ⟨t.field.lo,t.field.hi⟩
  let a : OwnerShape.Span := ⟨t.argument.lo,t.argument.hi⟩
  let chain : OwnerShape.Tree := .node .chain w [
    .node .paren r [],.node .field f [],.node .argument a [.node .chain a [.node .paren a []]]]
  ⟨path,raw,[.node true (.node .other w [.node .bindingBody w [chain]])],some []⟩

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected C661 and C662 fixture directories")
  let old : System.FilePath := ⟨a⟩
  let added : System.FilePath := ⟨b⟩
  for (folder,name,expected) in [
    (old,"entry.yu",qpath), (old,"extra-space.yu",qpath), (old,"utf8-prefix.yu",qpath),
    (old,"unselectable.yu",qpath), (old,"field-entry.yu",.expression windExpr),
    (old,"companion-entry.yu",.singleField (bs "slot") windExpr),
    (added,"quoted-punctuation.yu",.expression windExpr), (added,"field-if.yu",qpath)
  ] do
    let file ← IO.FS.readBinFile (folder / name)
    let raw := file.data.toList
    let plan := argumentSite raw
    check s!"{name}: physical source argument has exact modeled spelling and class"
      (plan.map ArgPacket.argument == some expected)
    if name == "extra-space.yu" then
      let some p := plan | throw (IO.userError "missing extra-space original geometry")
      let snap := synthetic name raw p.physical
      check "extra-space modeled operand, original physical spans, and supplied same-root observation agree"
        (checkArgSite name raw snap == some p)
  for (folder,name) in [
    (old,"reserved-argument.yu"),(added,"field-if-with-reserved-argument.yu")
  ] do
    let file ← IO.FS.readBinFile (folder / name)
    let raw := file.data.toList
    let some physical := fixedSourcePlan raw | throw (IO.userError "malformed still has physical raw geometry")
    let snap := synthetic name raw physical
    check s!"{name}: supplying a fabricated clean shape no longer rescues the malformed local operand"
      (alignFixedSource name raw snap == some physical &&
        argumentSite raw == none && checkArgSite name raw snap == none)
  for name in ["no-call.yu","line-comment.yu","open-block-comment.yu"] do
    let file ← IO.FS.readBinFile (old / name)
    check s!"{name}: does not supply an original raw argument site"
      ((argumentSite file.data.toList).isNone)
  check "ASCII horizontal spacing inside this subset does not require canonical spelling"
    (readArgument (bs "( \t{ slot \t: wind\t released } \t )") ==
      some (.singleField (bs "slot") windExpr))
  check "reserved-like prefixes remain distinct ordinary names"
    (readArgument (bs "(iffy elsewhere)") ==
      some (.expression (.apply (.bare (bs "iffy")) (.bare (bs "elsewhere")))))
  check "extra path segments, empty arguments, unhandled quotes and multi-field arguments are outside scope"
    (["(a::b::c)","()","(\"a\")","({slot: x, other: y})"].all
      (fun s => (readArgument (bs s)).isNone))
