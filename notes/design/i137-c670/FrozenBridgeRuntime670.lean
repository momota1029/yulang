import FrozenBridge670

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
  let clean ← getOriginal old "clean.yu" "spare.yu"
  let q : OccurrenceQuery := ⟨"entry.yu",21⟩
  let packet : Reply Unit MethodFault := .diagnostic [exactFault]
  let files := [entry,winner,spare]
  let some p := fixedSourcePlan entry.bytes | throw (IO.userError "original raw plan missing")
  let port0 := port q.file p
  let port0 := {port0 with pack := fun _ => []}
  check "exact frozen loader and static roster derive the original diagnostic and all four cited windows"
    (frozenFaults files q == some [exactFault] && frozenStaticOnly files q == some packet &&
      (archivedSites files q).map LexicalSite.window == [⟨1145,1202⟩])
  check "repaired model uses legacy pack selected by the original query, not the supplied pack callback"
    (repairedProjected port0 files q == some packet && checkProjected port0 files q packet)
  check "loaded private impl has static fault whereas the exact clean replacement has none"
    (frozenFaults [entry,winner,clean] q == some [] &&
      (frozenStaticOnly [entry,winner,clean] q).isNone)
  for (file,oldOK,newOK) in [("extra-space.yu",false,true),("open-block-comment.yu",true,false),
      ("reserved-argument.yu",true,false),("no-call.yu",false,false),("line-comment.yu",false,false),
      ("unselectable.yu",true,true),("utf8-prefix.yu",true,true)] do
    let variant ← getOriginal new file "entry.yu"
    let inputs := [variant,winner,spare]
    let pick := port q.file ((fixedSourcePlan variant.bytes).getD p)
    check s!"{file}: archived static packet unchanged, frozen and repaired model endpoints compared"
      (frozenFaults inputs q == some [exactFault] &&
       (frozen651StaticOnly inputs q == some packet) == oldOK &&
       (runPilot651 (inputs.map asOriginal) (asQuery q) == some (.staticRejected [exactFault])) == oldOK &&
       checkPilot651 (inputs.map asOriginal) (asQuery q) (.staticRejected [exactFault]) == oldOK &&
       (repairedProjected pick inputs q == some packet) == newOK &&
       checkProjected pick inputs q packet == newOK)
  check "frozen ordinal and wrong file route reject before a valid-looking parse can be used"
    (![20,22].any (fun n => checkProjected port0 files {q with ordinal := n} packet) &&
      !checkProjected port0 files {q with file := "winner.yu"} packet)
  let ignored : OriginalPayload := ⟨"unloaded.yu",[255,254,192,10]⟩
  check "real frozen loader does not decode an unloaded malformed UTF-8 payload"
    (frozenFaults (files++[ignored]) q == some [exactFault] &&
     checkProjected port0 (files++[ignored]) q packet)
  let alternative : OriginalPayload := ⟨"winner/mod.yu",[]⟩
  check "additional competing module path is not equivalent to an unread byte change"
    ((frozenFaults (files++[alternative]) q).isNone &&
     !checkProjected port0 (files++[alternative]) q packet)
  check "exact real static duplicate packet is rejected independently of the source evidence"
    (!checkProjected port0 files q (.diagnostic [exactFault,exactFault]))
