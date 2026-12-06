import BundleGate668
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
  let d : System.FilePath := ⟨args[1]!⟩
  let source ← IO.FS.readBinFile (d / "extra-space.yu")
  let other ← IO.FS.readBinFile (d / "reserved-argument.yu")
  let raw := source.data.toList
  let some p := tapePlan raw | throw (IO.userError "physical plan")
  let q : OccurrenceQuery := ⟨"extra-space.yu",21⟩
  let rows : List LexicalSite := [⟨q.file,21,p.window⟩]
  let snap := synthetic raw p.window p.spans q.file
  let selected : OriginalPayload := ⟨q.file,raw⟩
  let unrelated : OriginalPayload := ⟨"spare.yu",other.data.toList⟩
  let invalid : OriginalPayload := ⟨"spare.yu",[255,254,192,10]⟩
  let old : Option (Reply Nat String) := some (.diagnostic ["retained"])
  let run (files : List OriginalPayload) := gateBundle files rows q snap old
  check "model selects only one exact original path and retains its unmodified packet"
    (run [selected,unrelated] == old)
  check "replacement by invalid UTF-8 at another path does not enter local occurrence lookup"
    (run [selected,invalid] == old)
  check "two copies of the chosen path are not silently coalesced"
    (run [selected,selected] == none)
  check "byte-identical original under a different path cannot stand in for selected path"
    (run [⟨"other.yu",raw⟩] == none)
  check "opaque recovery-safety observation stays tied to bytes even if path is correct"
    (run [{selected with bytes := other.data.toList}] == none)
  check "duplicate original path does not block the separate resolved route"
    (gateBundle [selected,selected] rows q snap
      (some (.resolved 27) : Option (Reply Nat String)) == some (.resolved 27))
