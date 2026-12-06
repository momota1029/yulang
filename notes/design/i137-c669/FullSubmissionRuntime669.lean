import FullSubmission669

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
  let packet : Reply Nat String := .diagnostic txt
  let runOld (_ : List OriginalPayload) (_ : OccurrenceQuery) := some packet
  let probe := fun name raw =>
    match fixedSourcePlan raw with
    | none => false
    | some p =>
      let query : OccurrenceQuery := ⟨name,21⟩
      let orig : List OriginalPayload := [⟨name,raw⟩]
      let fetched := fun _ _ => some (mock name raw p)
      (guardedFullReply runOld fetched orig query == some packet) &&
        submitFull runOld fetched orig query packet
  for (folder,name,accept) in [
    (old,"extra-space.yu",true),(added,"field-if.yu",true),
    (old,"reserved-argument.yu",false),(added,"field-if-with-reserved-argument.yu",false)
  ] do
    let file ← IO.FS.readBinFile (folder/name)
    check s!"{name}: complete binding grammar at both modeled entrypoints" (probe name file.data.toList == accept)
  let listed := bs "my x = ([wind released]).f ([wind released])\n"
  let some f := fullCall listed | throw (IO.userError "listed form")
  check "known receipt admits the narrow listed receiver and listed argument without changing bytes"
    (probe "listed.yu" listed && f.binding == bs "x" &&
      f.receiver == .listed (bs "wind") (bs "released") &&
      f.argument == .listed (bs "wind") (bs "released"))
  let bad := bs "my if = ([wind released]).f ([wind released])\n"
  check "a reserved binding name fails even if the physical plan and fabricated clean tree agree"
    ((fixedSourcePlan bad).isSome && !probe "bad-binding.yu" bad)
  let named := bs "my x = (r).if (if else)\n"
  check "a permitted fixed-field spelling does not legalize the contextual argument"
    ((fixedSourcePlan named).isSome && !probe "fixed-bad.yu" named)
  let d : List OriginalPayload := [⟨"listed.yu",listed⟩]
  let q : OccurrenceQuery := ⟨"listed.yu",21⟩
  let held := mock q.file listed f.physical
  check "wrong ordinal cannot use the same listed grammar and witnessed span"
    (!submitFull runOld (fun _ _ => some held) d {q with ordinal := 22} packet)
  check "same packet must not survive unknown recovery or reordering"
    (!submitFull runOld (fun _ _ => some {held with recoveries := ⟨1,none⟩}) d q packet &&
     !submitFull runOld (fun _ _ => some held) d q (.diagnostic txt.reverse))
  check "a modeled normal reply is still independent of this grammar and acquisition"
    (submitFull (fun _ _ => some (.resolved (Fault:=String) 51)) (fun _ _ => none) d q (.resolved 51))
