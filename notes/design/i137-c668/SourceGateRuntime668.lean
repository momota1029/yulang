import SourceGate668
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C666

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def synthetic (raw : List UInt8) (w : Range) (x : Three) (path : String) :
    OriginalWindowGuard.Observation :=
  let w' : OwnerShape.Span := ⟨w.lo,w.hi⟩
  let r : OwnerShape.Span := ⟨x.receiver.lo,x.receiver.hi⟩
  let f : OwnerShape.Span := ⟨x.field.lo,x.field.hi⟩
  let a : OwnerShape.Span := ⟨x.argument.lo,x.argument.hi⟩
  let b : OwnerShape.Tree := .node .bindingBody w' [.node .chain w'
    [.node .paren r [], .node .field f [], .node .argument a [.node .chain a [.node .paren a []]]]]
  ⟨path,raw,[.node true (.node .other w' [b])],some []⟩

def main (args : List String) : IO Unit := do
  if args.length ≠ 2 then throw (IO.userError "exact quoted fixture and archived control directory")
  let folder : System.FilePath := ⟨args[1]!⟩
  let file ← IO.FS.readBinFile (folder / "extra-space.yu")
  let raw := file.data.toList
  let some p := tapePlan raw | throw (IO.userError "physical plan")
  let q : OccurrenceQuery := ⟨"extra-space.yu",21⟩
  let sites : List LexicalSite := [⟨q.file,21,p.window⟩]
  let files : List OriginalPayload := [⟨q.file,raw⟩]
  let snap := synthetic raw p.window p.spans q.file
  let held : HeldParse := ⟨11,0,0,q.file,raw⟩
  let acq : Acquired := ⟨sites,held,⟨11,snap.entries⟩,⟨11,some []⟩⟩
  let old : Option (Reply Nat String) := some (.diagnostic ["unchanged"])
  let oldScan (_ : List OriginalPayload) (_ : OccurrenceQuery) := old
  let mock (_ : List OriginalPayload) (_ : OccurrenceQuery) := some acq
  check "source-only entry may be given locally mocked procedures without new caller evidence arguments"
    (runSourceGate oldScan mock files q == old)
  check "a mock that ignores requested occurrence still cannot authorize a wrong ordinal"
    (runSourceGate oldScan mock files {q with ordinal := 20} == none)
  check "missing acquisition blocks a diagnostic even if old static base claims one"
    (runSourceGate oldScan (fun _ _ => none) files q == none)
  check "normal route is unchanged without a node or recovery acquisition"
    (runSourceGate (fun _ _ => some (.resolved 81) : List OriginalPayload →
      OccurrenceQuery → Option (Reply Nat String)) (fun _ _ => none) files q == some (.resolved 81))
