import StaticGate668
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
  let file ← IO.FS.readBinFile (d / "extra-space.yu")
  let un ← IO.FS.readBinFile (d / "unselectable.yu")
  let raw := file.data.toList
  let some p := tapePlan raw | throw (IO.userError "expected physical plan")
  let q : OccurrenceQuery := ⟨"extra-space.yu",21⟩
  let s : LexicalSite := ⟨q.file,21,p.window⟩
  let snap := synthetic raw p.window p.spans q.file
  let unknown := {snap with recovery := none}
  let gate := gateReply (Successful := Nat) (Fault := String) [s] q raw
  let faults : Option (Reply Nat String) := some (.diagnostic ["wrong","extra"])
  check "same original with independent synthetic occurrence keeps the exact old packet"
    (gate snap faults == faults)
  check "missing projection blocks a pending old diagnostic, not its normal reply"
    (gate unknown faults == none && gate unknown (some (.resolved 43)) == some (.resolved 43))
  check "an impossible empty old diagnostic is not promoted to a source result"
    (gate snap (some (.diagnostic [])) == none)
  check "no old static scan result stays absent even when the occurrence is valid"
    (gate snap none == none)
  check "wrong source cannot borrow a diagnostic but does not change the separate normal route"
    (gate {snap with sourcePath := "other.yu"} faults == none &&
      gate {snap with sourcePath := "other.yu"} (some (.resolved 53)) == some (.resolved 53))
  let bytes := un.data.toList
  let some up := tapePlan bytes | throw (IO.userError "unselectable still has physical geometry")
  let uq : OccurrenceQuery := ⟨"unselectable.yu",21⟩
  let us : LexicalSite := ⟨uq.file,21,up.window⟩
  let uo := synthetic bytes up.window up.spans uq.file
  check "original unselectable spelling can keep the model diagnostic without any candidate selection input"
    (gateReply [us] uq bytes uo faults == faults)
