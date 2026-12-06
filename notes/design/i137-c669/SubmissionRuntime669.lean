import Submission669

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

def mock (path : String) (raw : Bytes) (p : FieldPacket) (lexOrd : Nat := 21) : Acquired :=
  let snap := synthetic path raw p
  ⟨[⟨path,lexOrd,p.window⟩],⟨1,0,0,path,raw⟩,⟨1,snap.entries⟩,⟨1,snap.recovery⟩⟩

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected C661 and C662 fixture directories")
  let old : System.FilePath := ⟨a⟩
  let added : System.FilePath := ⟨b⟩
  let txt := ["wrong","second"]
  let oldPacket : Reply Nat String := .diagnostic txt
  let runOld (_ : List OriginalPayload) (_ : OccurrenceQuery) := some oldPacket
  for (folder,name,success) in [
    (old,"extra-space.yu",true),(old,"unselectable.yu",true),(added,"quoted-punctuation.yu",true),
    (old,"reserved-argument.yu",false),(added,"field-if-with-reserved-argument.yu",false)
  ] do
    let file ← IO.FS.readBinFile (folder/name)
    let raw := file.data.toList
    let some p := fixedSourcePlan raw | throw (IO.userError "expected source geometry")
    let held := mock name raw p
    let files : List OriginalPayload := [⟨name,raw⟩]
    let q : OccurrenceQuery := ⟨name,21⟩
    let fetch := fun _ _ => some held
    check s!"{name}: modeled run and submission agree after separate original-byte grammar check"
      (((guardedReply runOld fetch files q).isSome == success) &&
        submit runOld fetch files q oldPacket == success)
    if name == "extra-space.yu" then
      check "exact packet order and multiplicity stay part of submission identity"
        (!submit runOld fetch files q (.diagnostic txt.reverse) &&
         !submit runOld fetch files q (.diagnostic (txt++txt)))
      check "query ordinal and path cannot borrow valid bytes or a supplied unrelated observation"
        (!submit runOld fetch files {q with ordinal := 20} oldPacket &&
         !submit runOld fetch files {q with file := "elsewhere.yu"} oldPacket)
      check "no recovery projection and foreign stored brand block diagnostic submission"
        (!submit runOld (fun _ _ => some {held with recoveries := ⟨1,none⟩}) files q oldPacket &&
         !submit runOld (fun _ _ => some {held with recoveries := ⟨2,some []⟩}) files q oldPacket)
      check "an unavailable native observation blocks a diagnostic but never edits the old normal route"
        (!submit runOld (fun _ _ => none) files q oldPacket &&
         submit (fun _ _ => some (.resolved (Fault:=String) 51)) (fun _ _ => none) files q (.resolved 51))
      check "unselected malformed UTF-8 is not read by the source filter, with old static packet held fixed"
        (submit runOld fetch (files++[⟨"irrelevant.yu",[255,254,192,10]⟩]) q oldPacket)
