import HeldCapture668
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
  let foreign : HeldParse := {held with brand := 12}
  let nodes : RootCapture := ⟨held.brand,snap.entries⟩
  let clean : RecoveryCapture := ⟨held.brand,some []⟩
  let old : Option (Reply Nat String) := some (.diagnostic ["unchanged"])
  check "same-brand cloned capture can carry the synthetic packet through the original bundle"
    (replayHeld files sites q held nodes clean old == old)
  check "bytes and public metadata can coincide across distinct model acquisitions"
    (held.source == foreign.source && held.revision == foreign.revision &&
      held.syntaxFingerprint == foreign.syntaxFingerprint && held.brand != foreign.brand)
  check "do not combine a foreign recovery read with the genuine root read"
    (replayHeld files sites q held nodes {clean with captureBrand := foreign.brand} old == none)
  check "do not combine a foreign root read with the genuine recovery read"
    (replayHeld files sites q held {nodes with captureBrand := foreign.brand} clean old == none)
  check "same brand without recoveries is unavailable, not a clean observation"
    (replayHeld files sites q held nodes {clean with projected := none} old == none)
  check "foreign capture does not block separate resolved output"
    (replayHeld (Fault := String) files sites q held {nodes with captureBrand := foreign.brand}
      clean (some (.resolved 19)) == some (.resolved 19))
