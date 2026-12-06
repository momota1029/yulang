import ScopeMask670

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

def exactFault : UnexpectedName :=
  ⟨⟨"AuditOne","entry.yu",14,751,759⟩,⟨"AuditOne","spare.yu",1,67,75⟩,
   ⟨"audit","entry.yu",14,774,779⟩,⟨"wrong","spare.yu",1,131,136⟩⟩

def fetchFile (dir : System.FilePath) (rawName path : String) : IO OriginalPayload := do
  let b ← IO.FS.readBinFile (dir/rawName)
  return ⟨path,b.data.toList⟩

def main (args : List String) : IO Unit := do
  let [a] := args | throw (IO.userError "expected original C650 data")
  let root := System.FilePath.mk a
  let entry ← fetchFile root "entry.yu" "entry.yu"
  let winner ← fetchFile root "winner.yu" "winner.yu"
  let spare ← fetchFile root "1-my-extra.yu" "spare.yu"
  let query : OccurrenceQuery := ⟨"entry.yu",21⟩
  let fs := [exactFault]
  let packet : Reply Nat UnexpectedName := .diagnostic fs
  let load := ["entry.yu","winner.yu","spare.yu"]
  let all : List OriginalPayload := [entry,winner,⟨"dormant.yu",[1]⟩,spare,⟨"dormant.yu",[2]⟩,⟨"elsewhere.yu",[3]⟩]
  let some p := fixedSourcePlan entry.bytes | throw (IO.userError "missing original call")
  let f := port query.file p
  let old : StaticEngine Nat UnexpectedName := fun files _ =>
    if files.length = 6 && (matching files "dormant.yu").all (fun f => f.bytes.isEmpty) then some packet else none
  let revised := patchBytes "dormant.yu" [255,254,192,10] (patchBytes "elsewhere.yu" [193,255] all)
  let visible := exposeBytes load
  check "protected path order and multiplicity survive without exposing ignored bytes"
    ((visible revised).map OriginalPayload.file == all.map OriginalPayload.file &&
       (matching (visible revised) "dormant.yu").length == 2 &&
       (matching (visible revised) "dormant.yu").all (fun f => f.bytes.isEmpty))
  check "both scheduled endpoints remain invariant under multiple unloaded invalid UTF-8 replacements"
    (scopedRun load f (verifyOldOrigins old) all query == some packet &&
       scopedRun load f (verifyOldOrigins old) revised query == some packet &&
       scopedCheck load f (verifyOldOrigins old) revised query packet)
  check "selected input bytes remain identical through the masked pack"
    (uniqueOriginal (visible revised) "entry.yu" == some entry.bytes)
  check "hiding a physically present implementation file prevents even known bytes from being cited"
    (!(scopedCheck ["entry.yu","winner.yu"] f (verifyOldOrigins old) all query packet) &&
       !(packetOriginsCheck (exposeBytes ["entry.yu","winner.yu"] all) fs))
  check "an actual loaded edit can change the diagnostic verdict"
    (!scopedCheck load f (verifyOldOrigins old) (patchBytes "spare.yu" [] revised) query packet)
  check "an explicitly unselected entry request is never parsed by the scoped model"
    ((scopedRun ["winner.yu","spare.yu"] f old revised query).isNone)
