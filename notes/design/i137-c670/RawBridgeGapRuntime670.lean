import RawBridgeGap670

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
  let f := port q.file p
  let unknown := {f with parse := fun _ _ _ => none}
  check "source-only spelling does not depend on whether any parser observation can be acquired"
    ((readRawScoped files q).isSome && (repairedProjected unknown files q).isNone &&
      !checkProjected unknown files q packet)
  check "the same exact code and static packet are admitted once an appropriate controlled host witness exists"
    (frozenFaults files q == some [exactFault] && checkProjected f files q packet)
  for (name,want) in [("extra-space.yu",true),("open-block-comment.yu",false),("reserved-argument.yu",false)] do
    let a ← getOriginal new name "entry.yu"
    let variants := [a,winner,spare]
    check s!"{name}: pure archived scope and original-byte grammar compared independently of host"
      ((readRawScoped variants q).isSome == want &&
        frozenFaults variants q == some [exactFault])
  check "even source-only work requires the exact archived lexical ordinal"
    ((readRawScoped files {q with ordinal := 20}).isNone &&
       (readRawScoped files {q with ordinal := 22}).isNone)
