import JoinedSourceDomain671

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

open Dots.I137.C671 Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131 (runPilot648)

def noProduct : FrontEnd Unit :=
  ⟨fun _ => [],fun _ _ _ => none,fun _ => "",fun _ => [],fun _ => [],fun _ => none⟩

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected pinned originals and C661 inputs")
  let fixtures := System.FilePath.mk a
  let variants := System.FilePath.mk b
  let entry ← getOriginal fixtures "entry.yu" "entry.yu"
  let winner ← getOriginal fixtures "winner.yu" "winner.yu"
  let clean ← getOriginal fixtures "clean.yu" "spare.yu"
  let bad ← getOriginal fixtures "1-my-extra.yu" "spare.yu"
  let q : OccurrenceQuery := ⟨"entry.yu",21⟩
  let healthy := [entry,winner,clean]
  let sick := [entry,winner,bad]
  let a0 := runPilot648 (healthy.map asOriginal) (asQuery q)
  check "clean written call may have no product, yet filling the unused guard keeps the real original resolved trace"
    ((readRawScoped healthy q).isSome && calibratedGuard noProduct healthy q &&
      frozenFaults healthy q == some [] && a0.isSome &&
      withJoinedGuard noProduct healthy q == a0.map .resolved &&
      runWithDiagnosticGuard (fun _ _ => calibratedGuard noProduct healthy q)
           (healthy.map asOriginal) (asQuery q) == a0.map .resolved)
  check "with a genuine nonempty scanner result the same missing acquisition is not excused by raw spelling"
    ((readRawScoped sick q).isSome && frozenFaults sick q == some [exactFault] &&
     !calibratedGuard noProduct sick q && (withJoinedGuard noProduct sick q).isNone)
  let extra ← getOriginal variants "extra-space.yu" "entry.yu"
  let eb := [extra,winner,bad]
  let some p := fixedSourcePlan extra.bytes | throw (IO.userError "expected authentic extra-space spelling")
  check "nonempty exact diagnostic uses a supplied controlled product rather than the fallback guard"
    ((readRawScoped eb q).isSome && !calibratedGuard noProduct eb q &&
      calibratedGuard (port q.file p) eb q &&
      withJoinedGuard (port q.file p) eb q == some (.staticRejected [exactFault]))
  let junk : OriginalPayload := ⟨"spare.yu",[255,0,127]⟩
  let unreadable := [entry,winner,junk]
  check "changing an unused guard cannot rescue failed original loader, even when forced true"
    ((frozenFaults unreadable q).isNone &&
      (runWithDiagnosticGuard (fun _ _ => true)
          (unreadable.map asOriginal) (asQuery q)).isNone &&
      (withJoinedGuard noProduct unreadable q).isNone)
