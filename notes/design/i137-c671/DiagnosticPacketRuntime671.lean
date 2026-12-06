import DiagnosticPacket671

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

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (NameWindow MethodFaultKind)
open Dots.I137.C671

def readName (files : List OriginalPayload) (n : NameWindow) : Bool :=
  match files.filter (fun p => p.file == n.site.path) with
  | [p] =>
    n.site.lo < n.site.hi && n.site.hi ≤ p.bytes.length &&
      (p.bytes.drop n.site.lo).take (n.site.hi - n.site.lo) ==
         n.name.toUTF8.data.toList
  | _ => false

def allNames (files : List OriginalPayload) (d : MethodFault) : Bool :=
  [d.role,d.implementation,d.signature,d.method].all (readName files)

def showName (n : NameWindow) : String :=
  s!"{n.name}@{n.site.path}:{n.site.row}:[{n.site.lo},{n.site.hi})"

def showFault (d : MethodFault) : String :=
  s!"{repr d.kind} {showName d.role} {showName d.implementation} {showName d.signature} {showName d.method}"

-- The eight expectation rows below are from the pinned independent C650 audit,
-- Runtime.lean blob c6574175b6131c31e734b3502b96e4fa3cbf7ad4.
private def pinnedExpected : List (String × MethodFault) := [
    ("1-my-missing", ⟨.missing, ⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩, ⟨"AuditOne",⟨"spare.yu",1,67,75⟩⟩,
      ⟨"audit",⟨"entry.yu",14,774,779⟩⟩, ⟨"audit",⟨"entry.yu",14,774,779⟩⟩⟩),
    ("1-my-extra", ⟨.unexpected, ⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩, ⟨"AuditOne",⟨"spare.yu",1,67,75⟩⟩,
      ⟨"audit",⟨"entry.yu",14,774,779⟩⟩, ⟨"wrong",⟨"spare.yu",1,131,136⟩⟩⟩),
    ("1-pub-missing", ⟨.missing, ⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩, ⟨"AuditOne",⟨"spare.yu",1,68,76⟩⟩,
      ⟨"audit",⟨"entry.yu",14,774,779⟩⟩, ⟨"audit",⟨"entry.yu",14,774,779⟩⟩⟩),
    ("1-pub-extra", ⟨.unexpected, ⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩, ⟨"AuditOne",⟨"spare.yu",1,68,76⟩⟩,
      ⟨"audit",⟨"entry.yu",14,774,779⟩⟩, ⟨"wrong",⟨"spare.yu",1,132,137⟩⟩⟩),
    ("2-my-missing", ⟨.missing, ⟨"AuditPair",⟨"entry.yu",15,797,806⟩⟩, ⟨"AuditPair",⟨"spare.yu",1,67,76⟩⟩,
      ⟨"render",⟨"entry.yu",15,824,830⟩⟩, ⟨"render",⟨"entry.yu",15,824,830⟩⟩⟩),
    ("2-my-extra", ⟨.unexpected, ⟨"AuditPair",⟨"entry.yu",15,797,806⟩⟩, ⟨"AuditPair",⟨"spare.yu",1,67,76⟩⟩,
      ⟨"render",⟨"entry.yu",15,824,830⟩⟩, ⟨"wrong",⟨"spare.yu",1,140,145⟩⟩⟩),
    ("2-pub-missing", ⟨.missing, ⟨"AuditPair",⟨"entry.yu",15,797,806⟩⟩, ⟨"AuditPair",⟨"spare.yu",1,68,77⟩⟩,
      ⟨"render",⟨"entry.yu",15,824,830⟩⟩, ⟨"render",⟨"entry.yu",15,824,830⟩⟩⟩),
    ("2-pub-extra", ⟨.unexpected, ⟨"AuditPair",⟨"entry.yu",15,797,806⟩⟩, ⟨"AuditPair",⟨"spare.yu",1,68,77⟩⟩,
      ⟨"render",⟨"entry.yu",15,824,830⟩⟩, ⟨"wrong",⟨"spare.yu",1,141,146⟩⟩⟩)]

def phase (old : System.FilePath) (matrix : System.FilePath) : IO Unit := do
  let entry ← getOriginal old "entry.yu" "entry.yu"
  let winner ← getOriginal old "winner.yu" "winner.yu"
  let oldq : OccurrenceQuery := ⟨"entry.yu",21⟩
  let some p := fixedSourcePlan entry.bytes | throw (IO.userError "original raw plan missing")
  let port0 := {port oldq.file p with pack := fun _ => []}
  let table : List (String × List MethodFaultKind × String × String) :=
    [("1-my-extra.yu",[.unexpected],"AuditOne","audit"),
     ("1-my-missing.yu",[.missing],"AuditOne","audit"),
     ("1-pub-extra.yu",[.unexpected],"AuditOne","audit"),
     ("1-pub-missing.yu",[.missing],"AuditOne","audit"),
     ("2-my-extra.yu",[.unexpected],"AuditPair","render"),
     ("2-my-missing.yu",[.missing],"AuditPair","render"),
     ("2-pub-extra.yu",[.unexpected],"AuditPair","render"),
     ("2-pub-missing.yu",[.missing],"AuditPair","render"),
     ("wrong-only.yu",[.missing,.unexpected],"AuditOne","audit")]
  for (name,kinds,role,sig) in table do
    let fixture ← getOriginal matrix name "spare.yu"
    let files := [entry,winner,fixture]
    let some ds := frozenFaults files oldq | throw (IO.userError ("no scan result: " ++ name))
    let base := (name.dropEnd 3).toString
    let expected := (pinnedExpected.find? (fun pair => pair.1 == base)).map (fun pair => [pair.2])
    if let some expected := expected then
      check s!"{name}: matches independent pinned expectation for every byte offset, block and token" (ds == expected)
    for d in ds do IO.println s!"STATIC {name} {showFault d}"
    check s!"{name}: exact independently named role/kinds and all raw source locations; both projections accept"
      (ds.map MethodFault.kind == kinds && ds.all (fun d =>
        allNames files d && d.role.name == role && d.implementation.name == role &&
        d.signature.name == sig && d.role.site.path == "entry.yu" &&
        d.implementation.site.path == "spare.yu" &&
        match d.kind with
        | .missing => d.method == d.signature
        | .unexpected => d.method.name == "wrong" && d.method.site.path == "spare.yu") &&
       runPilot651 (files.map asOriginal) (asQuery oldq) == some (.staticRejected ds) &&
       checkPilot651 (files.map asOriginal) (asQuery oldq) (.staticRejected ds) &&
       repairedProjected port0 files oldq == some (.diagnostic ds) &&
       checkProjected port0 files oldq (.diagnostic ds))
    if name == "wrong-only.yu" then
      let [a,b] := ds | throw (IO.userError "ordered two-fault matrix")
      check "reordered or incomplete genuine fault set cannot be submitted"
        (!checkPilot651 (files.map asOriginal) (asQuery oldq) (.staticRejected [b,a]) &&
         !checkProjected port0 files oldq (.diagnostic [b,a]) &&
         !checkProjected port0 files oldq (.diagnostic [a]) &&
         !checkProjected port0 files oldq (.diagnostic [b]))
      let twin := {fixture with file := "twin.yu"}
      let withTwin := files ++ [twin]
      let altered := {b with method := {b.method with site := {b.method.site with path := "twin.yu"}}}
      check "byte-perfect forged window in an unloaded twin is rejected, while the good packet is invariant"
        (allNames withTwin altered && frozenFaults withTwin oldq == some ds &&
         checkProjected port0 withTwin oldq (.diagnostic ds) &&
         !checkProjected port0 withTwin oldq (.diagnostic [a,altered]))
      check "a genuine fault with forged method path or duplicate entry is not the exact packet"
        (!checkProjected port0 files oldq (.diagnostic [a,altered]) &&
         !checkProjected port0 files oldq (.diagnostic [a,b,b]))
  for (name,extra) in [("default.yu",false),("binary-default.yu",false),
                       ("1-my-missing.yu",true)] do
    let fixture ← getOriginal matrix name "spare.yu"
    let entry' ← if extra then getOriginal matrix "unloaded-entry.yu" "entry.yu" else pure entry
    let q := if extra then {oldq with ordinal := 20} else oldq
    let files := [entry',winner,fixture]
    IO.println s!"CLEAN? {name}, q={q.ordinal}: {((frozenFaults files q).map (·.length))}"
    check s!"{name} with original default or no loaded directive produces no static fault"
      (frozenFaults files q == some [] &&
       !checkProjected port0 files q (.diagnostic []))

def main (args : List String) : IO Unit := do
  let [old,matrix] := args | throw (IO.userError "expected exact C650 original and matrix directories")
  phase old matrix
