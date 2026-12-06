import SelectedEnvironment670

open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669 Dots.I137.C670

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

structure Product where
  file : String
  raw : Bytes
  entries : List HeldRoot.Entry
  recoveries : Option (List I137Observer662.Recovery)

def product (path : String) (raw : Bytes) (p : FieldPacket) : Product :=
  let w : OwnerShape.Span := ⟨p.window.lo,p.window.hi⟩
  let t := p.proposal.spans
  let r : OwnerShape.Span := ⟨t.receiver.lo,t.receiver.hi⟩
  let f : OwnerShape.Span := ⟨t.field.lo,t.field.hi⟩
  let a : OwnerShape.Span := ⟨t.argument.lo,t.argument.hi⟩
  let chain : OwnerShape.Tree := .node .chain w [
    .node .paren r [],.node .field f [],.node .argument a [.node .chain a [.node .paren a []]]]
  let owner : OwnerShape.Tree := .node .other w [.node .bindingBody w [chain]]
  ⟨path,raw,[.token,.node false (.node .other ⟨0,0⟩ []),.token,.node true owner],some []⟩

def port (path : String) (p : FieldPacket) : FrontEnd Product :=
  ⟨fun _ => [⟨path,21,p.window⟩],
   fun _ file raw => some (product file raw p), Product.file,Product.raw,Product.entries,Product.recoveries⟩

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (MethodFault)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136 (runPilot651 checkPilot651)

def exactFault : MethodFault :=
  ⟨.unexpected,⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩,
   ⟨"AuditOne",⟨"spare.yu",1,67,75⟩⟩,⟨"audit",⟨"entry.yu",14,774,779⟩⟩,
   ⟨"wrong",⟨"spare.yu",1,131,136⟩⟩⟩

def getOriginal (dir : System.FilePath) (name path : String) : IO OriginalPayload := do
  let buf ← IO.FS.readBinFile (dir/name)
  return ⟨path,buf.data.toList⟩

structure ExampleKey where
  revision : Nat
  imported : List String
  operators : List String
  deriving DecidableEq, Repr

structure Tagged where
  body : Product
  actual : ExampleKey

def passive : FrontEnd Tagged :=
  ⟨fun _ => [], fun _ _ _ => none,(·.body.file),(·.body.raw),(·.body.entries),(·.body.recoveries)⟩

def adapter (w : FieldPacket) (expected : Option ExampleKey)
    (returned : ExampleKey) : EnvParsePort ExampleKey Tagged :=
  ⟨fun _ _ _ => expected,fun _ _ file raw => some ⟨product file raw w,returned⟩,(·.actual)⟩

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected C650 originals and C661 variants")
  let old := System.FilePath.mk a
  let new := System.FilePath.mk b
  let entry ← getOriginal old "entry.yu" "entry.yu"
  let winner ← getOriginal old "winner.yu" "winner.yu"
  let spare ← getOriginal old "1-my-extra.yu" "spare.yu"
  let q : OccurrenceQuery := ⟨"entry.yu",21⟩
  let packet : Reply Unit MethodFault := .diagnostic [exactFault]
  let files := [entry,winner,spare]
  let some p := fixedSourcePlan entry.bytes | throw (IO.userError "original raw plan missing")
  let wanted : ExampleKey := ⟨2,["winner"],["+"]⟩
  let run := fun expected returned =>
    checkProjected (useSelectedEnvironment passive (adapter p expected returned)) files q packet
  check "matching environment permits the real archived packet with a controlled projection"
    (run (some wanted) wanted)
  check "same original and spans cannot rescue an earlier revision or a different operator context"
    (!run (some wanted) {wanted with revision := 1} &&
      !run (some wanted) {wanted with operators := []})
  check "selected dependency provenance also matters with the same operator spelling"
    (!run (some wanted) {wanted with imported := ["other"]})
  check "unavailable effective selection does not fall back to the old raw range"
    (!run none wanted)
  let exactly := useSelectedEnvironment passive (adapter p (some wanted) wanted)
  check "recovering node-only catalogue leaves the same selected environment and archived packet"
    (checkProjected (nodeOnlyPort exactly) files q packet)
  let a ← getOriginal new "reserved-argument.yu" "entry.yu"
  let some w := fixedSourcePlan a.bytes | throw (IO.userError "bad geometry")
  let chosen := useSelectedEnvironment passive (adapter w (some wanted) wanted)
  check "matching environment cannot admit ill-formed original argument even with matching mock shape"
    (!checkProjected chosen [a,winner,spare] q packet)
  let expectedNormal : Reply Nat MethodFault := .resolved 42
  check "an absent environment alone does not alter a previously resolved route"
    (checkOriginal (useSelectedEnvironment passive (adapter p none wanted))
      (fun _ _ => some expectedNormal) files q expectedNormal)
