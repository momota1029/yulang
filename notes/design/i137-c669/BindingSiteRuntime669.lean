import BindingSite669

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
  for (folder,name) in [(old,"entry.yu"),(old,"extra-space.yu"),(old,"utf8-prefix.yu"),
      (old,"unselectable.yu"),(old,"field-entry.yu"),(old,"companion-entry.yu"),
      (added,"quoted-punctuation.yu"),(added,"field-if.yu")] do
    let file ← IO.FS.readBinFile (folder/name)
    check s!"{name}: original ASCII binding name preserved through receiver and argument classification"
      ((fullCall file.data.toList).map FullCall.binding == some (bs "answer"))
  let listForm := bs "my x = ([wind released]).f ([wind released])\n"
  let some x := fullCall listForm | throw (IO.userError "listed legacy spelling")
  let witness := synthetic "list.yu" listForm x.physical
  check "legacy listed application is recognized at both positions without rewriting its bytes"
    (x.binding == bs "x" &&
     x.receiver == .listed (bs "wind") (bs "released") &&
     x.argument == .listed (bs "wind") (bs "released") &&
     checkFullCall "list.yu" listForm witness == some x)
  check "known listed shape cannot substitute for an unknown recovery projection"
    (checkFullCall "list.yu" listForm {witness with recovery := none} == none)
  check "actual binding-head prefix must contain one noncontextual name and equals"
    (fullCall (bs "my x extra = (r).f (a)\n") == none &&
      fullCall (bs "my if = (r).f (a)\n") == none &&
      (fullCall (bs "my\t answer  = (r).f (a)\n")).isSome)
  check "legacy list shape excludes more terms, empty payload and the contextual pair"
    (["([x])","([])","([f a b])","([if else])"].all
      (fun s => (readExtended (bs s)).isNone))
