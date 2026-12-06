import FrozenScope670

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

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (readLoadedMethods readMethodFaults)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136 (occurrenceGuard)

def main (args : List String) : IO Unit := do
  let [a] := args | throw (IO.userError "expected C650 originals")
  let dir := System.FilePath.mk a
  let entry ← getOriginal dir "entry.yu" "entry.yu"
  let winner ← getOriginal dir "winner.yu" "winner.yu"
  let spare ← getOriginal dir "1-my-extra.yu" "spare.yu"
  let clean ← getOriginal dir "clean.yu" "spare.yu"
  let unused : OriginalPayload := ⟨"unloaded.yu","my impl AuditOne grain:\n    our x.wrong u = \"bogus\"\n".toUTF8.data.toList⟩
  let originals := [entry,winner,spare,unused].map asOriginal
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let replacement : ByteArray := ⟨#[255,254,192,10]⟩
  check "unread substitution bytes are not valid UTF-8" (String.fromUTF8? replacement == none)
  let changed := patchArchived originals "unloaded.yu" replacement
  let some root := capturedUnique670 originals q.path | throw (IO.userError "root")
  let some blocks := readOriginalBlocks root | throw (IO.userError "root blocks")
  let some p := readEntry originals q.path | throw (IO.userError "old direct entry")
  let some packed := packEntry p q | throw (IO.userError "packed old original")
  let some static := readLoadedMethods packed | throw (IO.userError "static old scan")
  check "loaded scope is derived from real root directives, not from a hard-coded candidate path list"
    (directPlannedPaths blocks == some ["winner.yu","spare.yu"] &&
       p.children.map (fun c => c.file.path) == ["winner.yu","spare.yu"])
  check "the scan's every reported token belongs to an actually loaded static block"
    (static.tokens.all (fun t => packed.staticBlocks.any (fun b => b.original.origin.path == t.site.path)) &&
     packed.staticBlocks.all (fun b => b.original.origin.path != "unloaded.yu"))
  check "changing unread bytes to invalid UTF-8 preserves both actual C651 static endpoints"
    (readMethodFaults changed q == some [exactFault] &&
      (runPilot651 changed q == some (.staticRejected [exactFault])) &&
      checkPilot651 changed q (.staticRejected [exactFault]))
  check "authored read paths, guard and exact packed call also survive the unread replacement"
    ((readEntry changed q.path).map (fun e => e.children.map (fun c => c.file.path)) ==
      some ["winner.yu","spare.yu"] &&
     occurrenceGuard (List.map asOriginal [entry,winner,spare,unused]) q == occurrenceGuard changed q &&
     ((readEntry changed q.path).bind (fun e => packEntry e q)).map PackedEntry.call ==
        some packed.call)
  check "changing a loaded private implementation to the exact clean one removes the old static rejection"
    (readMethodFaults (patchArchived originals "spare.yu" clean.bytes.toByteArray) q == some [] &&
      !checkPilot651 (patchArchived originals "spare.yu" clean.bytes.toByteArray) q (.staticRejected [exactFault]))
  let competing := (originals++[⟨"winner/mod.yu",replacement⟩])
  check "physical competing path is kept and rejects both before and after its byte replacement"
    ((readEntry competing q.path).isNone &&
      (readEntry (patchArchived competing "winner/mod.yu" ByteArray.empty) q.path).isNone)
