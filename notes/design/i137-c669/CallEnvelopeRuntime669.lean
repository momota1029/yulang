import CallEnvelope669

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

def receiverClass : TinyReceiver → String
  | .expression (.expression _) => "expression"
  | .expression (.singleField ..) => "record"
  | .nominal _ => "nominal"
  | .lambdaField _ => "field-lambda"

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected C661 and C662 fixture directories")
  let old : System.FilePath := ⟨a⟩
  let added : System.FilePath := ⟨b⟩
  for (folder,name,receiver,method) in [
    (old,"entry.yu","record","render"), (old,"extra-space.yu","record","render"),
    (old,"utf8-prefix.yu","record","render"), (old,"unselectable.yu","record","auditImpossible"),
    (old,"field-entry.yu","field-lambda","render"), (old,"companion-entry.yu","nominal","render"),
    (added,"quoted-punctuation.yu","field-lambda","render"), (added,"field-if.yu","record","if")
  ] do
    let file ← IO.FS.readBinFile (folder / name)
    let raw := file.data.toList
    let some call := readCall raw | throw (IO.userError s!"no raw receiver/argument for {name}")
    check s!"{name}: receiver class {receiver} and fixed method spelling {method}"
      (receiverClass call.receiver == receiver && call.method == bs method)
    if name == "quoted-punctuation.yu" then
      let expected : TinyReceiver := .lambdaField ⟨bs "render",⟨bs "z",bs "\"場 ). 🌸\""⟩⟩
      check "quoted punctuation belongs to the original UTF-8 literal, not the outer method"
        (call.receiver == expected && call.argumentSite.argument == .expression windExpr)
    if name == "unselectable.yu" then
      let snap := synthetic name raw call.argumentSite.physical
      check "known synthetic same-tree receipt does not need selection/wiring for source occurrence"
        (checkCall name raw snap == some call && checkCall name raw {snap with recovery := none} == none)
  for (folder,name) in [(old,"reserved-argument.yu"),(added,"field-if-with-reserved-argument.yu")] do
    let file ← IO.FS.readBinFile (folder / name)
    check s!"{name}: complete receiver shape does not authorize malformed selected argument"
      (readCall file.data.toList == none)
  check "same receiver relation allows horizontal spacing before/after arrow and original UTF-8 literal"
    (readReceiver (bs "( { render : \\z \t->  \"場\" } )") ==
      some (.lambdaField ⟨bs "render",⟨bs "z",bs "\"場\""⟩⟩))
  check "unfinished literal, missing arrow, unsupported extra expression are not certified"
    (["({f: \\z -> \"a})","({f: \\z \"a\"})","({f: \\z -> \"a\" z})"].all
      (fun t => (readReceiver (bs t)).isNone))
