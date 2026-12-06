import BindingWhitespace670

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

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131 (readEntry)

def ownWords (s : String) : Bytes := s.toUTF8.data.toList

def represented (w : Range) : String := s!"[{w.lo},{w.hi})"

def main (args : List String) : IO Unit := do
  let [a,b,c] := args | throw (IO.userError "expected C650 originals and C661/C662 variants")
  let prior := System.FilePath.mk a
  let old := System.FilePath.mk b
  let extra := System.FilePath.mk c
  let entry ← getOriginal prior "entry.yu" "entry.yu"
  let winner ← getOriginal prior "winner.yu" "winner.yu"
  let spare ← getOriginal prior "1-my-extra.yu" "spare.yu"
  let q : OccurrenceQuery := ⟨"entry.yu",21⟩
  let expected := ownWords "answer"
  let spaces : List Bytes := [[],[32],[9],[32,9],[9,32]]
  let mut n : Nat := 0
  for prefixGap in spaces do
    for middleGap in spaces do
      for tailGap in spaces do
        let s := [109,121] ++ prefixGap ++ expected ++ middleGap ++ 61::tailGap
        let truth := if prefixGap.isEmpty then none else some expected
        unless readBindingHead s == truth do throw (IO.userError "binding gap classification")
        n := n+1
  check "independent horizontal binding gaps across the 125-entry matrix" (n==125)
  let some txt := String.fromUTF8? entry.bytes.toByteArray | throw (IO.userError "original UTF-8")
  let insert := ["my\tanswer = (","my answer\t= (","my answer =\t(",
                 "my   answer\t =    (","my \tanswer = \t("]
  for variant in insert do
    let bytes := (txt.replace "my answer = (" variant).toUTF8.data.toList
    let pinned := [{entry with bytes := bytes},winner,spare]
    check s!"{repr variant}: a horizontal source spelling preserves exact static report and raw binding"
      (bytes != entry.bytes && frozenFaults pinned q == some [exactFault] &&
       (readRawScoped pinned q).map FullCall.binding == some expected)
  check "split receiver-dot and missing argument gap are outside this exact fragment"
    ((fullCall (ownWords "my x = (r) .f (a)\n")).isNone &&
     (fullCall (ownWords "my x = (r).f(a)\n")).isNone)
  let catalog := [(old,["entry.yu","extra-space.yu","utf8-prefix.yu","unselectable.yu",
      "field-entry.yu","companion-entry.yu","line-comment.yu","open-block-comment.yu",
      "reserved-argument.yu","no-call.yu"]),(extra,["field-if.yu",
      "field-if-with-reserved-argument.yu","quoted-punctuation.yu"])]
  let mut read : Nat := 0
  for (dir,items) in catalog do
    for name in items do
      let raw ← getOriginal dir name "entry.yu"
      let slots := [raw,winner,spare]
      let derived := (readEntry (slots.map asOriginal) q.file).bind (fun r =>
        r.core.getLast?.map (fun block => block.origin.row + 1))
      let authored := {q with ordinal := derived.getD q.ordinal}
      if name == "companion-entry.yu" then
        check "companion declaration adds one real lexical row without changing the raw grammar's admissibility"
          (derived == some 22 && (readRawScoped slots q).isNone && (readRawScoped slots authored).isSome)
      match readRawScoped slots authored with
      | none =>
        let stage := if (archivedSites slots authored).isEmpty then "archived pack did not select site" else "raw spelling rejected"
        IO.println s!"ORIGINAL-BYTE PREDICTION {name} row {authored.ordinal}: {stage}"
      | some c =>
        let sp := c.physical.proposal.spans
        IO.println s!"ORIGINAL-BYTE PREDICTION {name} row {authored.ordinal}: {represented c.physical.window}; {represented sp.receiver}; {represented sp.field}; {represented sp.argument}"
      read := read+1
  check "complete archived prediction table; these are not native observations" (read==13)
