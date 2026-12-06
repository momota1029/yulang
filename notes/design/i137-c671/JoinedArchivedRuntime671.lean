import JoinedArchived671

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

open Dots.I137.C671
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131 (runPilot648)

def noProduct : FrontEnd Unit :=
  ⟨fun _ => [],fun _ _ _ => none,fun _ => "",fun _ => [],fun _ => [],fun _ => none⟩

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected pinned original fixture directories")
  let fixtures := System.FilePath.mk a
  let old := System.FilePath.mk b
  let entry ← getOriginal fixtures "entry.yu" "entry.yu"
  let winner ← getOriginal fixtures "winner.yu" "winner.yu"
  let good ← getOriginal fixtures "clean.yu" "spare.yu"
  let bad ← getOriginal fixtures "1-my-extra.yu" "spare.yu"
  let field ← getOriginal fixtures "field-entry.yu" "entry.yu"
  let companion ← getOriginal fixtures "companion-entry.yu" "entry.yu"
  let compWinner ← getOriginal fixtures "companion-winner.yu" "winner.yu"
  let q : OccurrenceQuery := ⟨"entry.yu",21⟩
  let cq := {q with ordinal := 22}
  for (label,e,w,q') in [("role",entry,winner,q),("field",field,winner,q),
                          ("companion",companion,compWinner,cq)] do
    let files := [e,w,good]
    let some a0 := runPilot648 (files.map asOriginal) (asQuery q') |
      throw (IO.userError ("real unchanged normal backend unavailable for " ++ label))
    check s!"{label}: composed real normal route including full trace survives unavailable diagnostic-product acquisition"
      (withJoinedGuard noProduct files q' == some (.resolved a0) &&
       runPilot651 (files.map asOriginal) (asQuery q') == some (.resolved a0))
    let files := [e,w,bad]
    let some [d] := frozenFaults files q' | throw (IO.userError ("missing local fault: " ++ label))
    check s!"{label}: the same absent acquisition does not let a static fault fall through to normal"
      (d.kind == exactFault.kind && d.method == exactFault.method &&
       (withJoinedGuard noProduct files q').isNone)
  let some p := fixedSourcePlan entry.bytes | throw (IO.userError "expected original raw spelling")
  for (name,oldOK,newOK) in [("extra-space.yu",false,true),("open-block-comment.yu",true,false),
      ("reserved-argument.yu",true,false),("no-call.yu",false,false),
      ("utf8-prefix.yu",true,true),("unselectable.yu",true,true)] do
    let e ← getOriginal old name "entry.yu"
    let fs := [e,winner,bad]
    let parse := port q.file ((fixedSourcePlan e.bytes).getD p)
    check s!"{name}: same original scanner packet under the exact archive and controlled product gate"
      ((runPilot651 (fs.map asOriginal) (asQuery q) == some (.staticRejected [exactFault])) == oldOK &&
       (withJoinedGuard parse fs q == some (.staticRejected [exactFault])) == newOK &&
       (repairedProjected parse fs q == some (.diagnostic [exactFault])) == newOK &&
       (withJoinedGuard noProduct fs q).isNone)
