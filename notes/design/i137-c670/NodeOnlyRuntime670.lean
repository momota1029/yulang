import FrozenBridge670
import NodeOnly670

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
  let ranges := fun (r : Admitted) => (r.site.ordinal,r.rawChild,r.rootOrdinal,r.spelling.physical.window)
  let normal := (admitOriginal f files q).map ranges
  let nodes := (admitOriginal (nodeOnlyPort f) files q).map ranges
  check "native node listing yields dense rank, not the raw child index or caller lexical ordinal"
    (normal == some (21,3,1,p.window) && nodes == some (21,1,1,p.window))
  check "real archived packet remains accepted through the projected node-only catalogue"
    (repairedProjected f files q == some packet && repairedProjected (nodeOnlyPort f) files q == some packet &&
      checkProjected f files q packet && checkProjected (nodeOnlyPort f) files q packet)
  let held := product q.file entry.bytes p
  let nodesOnlyRejected := fun proj =>
    let adapted := {f with parse := fun _ _ _ => some proj}
    !checkProjected adapted files q packet && !checkProjected (nodeOnlyPort adapted) files q packet
  check "selected node's off-window recovery veto is preserved even after tokens disappear"
    (nodesOnlyRejected {held with recoveries := some [⟨some 1,⟨9,12⟩⟩]})
  check "unknown projection does not turn into an empty recovery tape under token erasure"
    (nodesOnlyRejected {held with recoveries := none})
  check "duplicate real marked nodes remain ambiguous even when interleaved with tokens"
    (nodesOnlyRejected {held with entries := held.entries++[HeldRoot.Entry.token]++held.entries})
  let rawForeign := {f with parse := fun _ _ _ => some {held with recoveries := some [⟨some 3,⟨9,12⟩⟩]}}
  check "a number resembling a raw child index is not mistaken for the recovery owner rank"
    (checkProjected rawForeign files q packet && checkProjected (nodeOnlyPort rawForeign) files q packet)
  let negative ← getOriginal new "reserved-argument.yu" "entry.yu"
  let some w := fixedSourcePlan negative.bytes | throw (IO.userError "negative geometry")
  let shaped := port q.file w
  check "a densely re-enumerated synthetic CST still cannot legitimize original if else"
    (!checkProjected (nodeOnlyPort shaped) [negative,winner,spare] q packet)
