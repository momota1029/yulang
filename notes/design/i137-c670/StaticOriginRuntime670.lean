import StaticOrigin670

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
  let [a,b] := args | throw (IO.userError "expected C650 originals and C661 contrasts")
  let root := System.FilePath.mk a
  let c661 := System.FilePath.mk b
  let entry ← fetchFile root "entry.yu" "entry.yu"
  let winner ← fetchFile root "winner.yu" "winner.yu"
  let spare ← fetchFile root "1-my-extra.yu" "spare.yu"
  let clean ← fetchFile root "clean.yu" "spare.yu"
  let fs := [exactFault]
  let all := [entry,winner,spare]
  let query : OccurrenceQuery := ⟨"entry.yu",21⟩
  let packet : Reply Nat UnexpectedName := .diagnostic fs
  let static : StaticEngine Nat UnexpectedName := fun _ _ => some packet
  let old := verifyOldOrigins static
  let some p := fixedSourcePlan entry.bytes | throw (IO.userError "missing original")
  let f := port query.file p
  check "four audited spelling and byte-window references reread on the exact three C650 originals"
    (packetOriginsCheck all fs && [751,67,774,131] == (references exactFault).map TokenOrigin.lo)
  check "model preserves the exact frozen audit descriptor on both endpoints"
    (runOriginal f old all query == some packet && checkOriginal f old all query packet)
  for (name,expect) in [("extra-space.yu",true),("reserved-argument.yu",false),
      ("open-block-comment.yu",false),("no-call.yu",false)] do
    let alt ← fetchFile c661 name "entry.yu"
    let inputs := [alt,winner,spare]
    let model := port query.file ((fixedSourcePlan alt.bytes).getD p)
    check s!"{name}: exact audit references still match; the source gate alone changes verdict"
      (packetOriginsCheck inputs fs && (runOriginal model old inputs query).isSome == expect &&
        checkOriginal model old inputs query packet == expect)
  let changed := {exactFault with methodName := {exactFault.methodName with ordinal := 9}}
  check "a changed ordinal or duplicate packet does not pass exact identity even if window membership matches"
    (packetOriginsCheck all [changed] &&
      !checkOriginal f old all query (.diagnostic [changed]) &&
      !checkOriginal f old all query (.diagnostic (fs++fs)))
  check "moving the cited byte range or switching role and implementation provenance cannot pass"
    (!packetOriginsCheck all [{exactFault with methodName := {exactFault.methodName with lo := 132}}] &&
     !checkOriginal f old all query (.diagnostic [{exactFault with roleName := exactFault.implementationName, implementationName := exactFault.roleName}]))
  check "an old diagnostic supplied for changed spare bytes is not replayed against the wrong source"
    (!packetOriginsCheck [entry,winner,clean] fs &&
     (runOriginal f old [entry,winner,clean] query).isNone)
  check "unavailable parser and provenance check do not interfere with the normal static route"
    (checkOriginal {f with parse := fun _ _ _ => none}
      (verifyOldOrigins (fun _ _ => some (.resolved 42))) all query (.resolved 42))
