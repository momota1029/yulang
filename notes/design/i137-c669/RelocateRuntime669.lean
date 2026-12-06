import WholeRelocation669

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
  let headBytes := bs "// 雪 ). = ( これは目印ではない\nmy spare = \"猫\"\n"
  for (folder,name) in [
    (old,"extra-space.yu"),(old,"utf8-prefix.yu"),(old,"unselectable.yu"),
    (old,"companion-entry.yu"),(old,"reserved-argument.yu"),
    (added,"quoted-punctuation.yu"),(added,"field-if-with-reserved-argument.yu")
  ] do
    let file ← IO.FS.readBinFile (folder/name)
    let raw := file.data.toList
    check s!"{name}: complete physical selector, grammar result and opaque ranges shift by native byte length"
      (fullCall (headBytes++raw) == (fullCall raw).map (moveCall headBytes.length) &&
        maskTape (headBytes++raw) == (maskTape raw).map (List.map (moveZone headBytes.length)))
  let ref ← IO.FS.readBinFile (old/"entry.yu")
  let utf ← IO.FS.readBinFile (old/"utf8-prefix.yu")
  let raw := ref.data.toList
  let shiftBy := utf.size-((ref : ByteArray).size)
  check "archived UTF-8 prefix replacement reproduces byte displacement without moving the terminal spelling"
    (shiftBy == 3 && fullCall utf.data.toList == (fullCall raw).map (moveCall shiftBy))
  let some p := fullCall raw | throw (IO.userError "entry full call")
  let oldReceipt := synthetic "entry.yu" raw p.physical
  check "same normalized call does not authenticate a stale observation of the pre-insertion bytes"
    (checkFullCall "entry.yu" raw oldReceipt == some p && checkFullCall "entry.yu" (headBytes++raw) oldReceipt == none)
  let badPrefix := bs "/* 前行から開いたコメント\n"
  check "prefix opening a comment violates incoming scope; raw selector correctly overrides naive translation"
    (fullCall (badPrefix++raw) == none && fullAt (badPrefix++raw) (moveField badPrefix.length p.physical) ==
      some (moveCall badPrefix.length p))
