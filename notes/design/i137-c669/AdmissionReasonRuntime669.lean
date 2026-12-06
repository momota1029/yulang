import AdmissionReason669

open Dots.I137.C669 Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

def bs (s : String) := s.toUTF8.data.toList

def synthetic (path : String) (raw : Bytes) (p : FieldPacket) :
    OriginalWindowGuard.Observation :=
  let w : OwnerShape.Span := ⟨p.window.lo,p.window.hi⟩
  let t := p.proposal.spans
  let r : OwnerShape.Span := ⟨t.receiver.lo,t.receiver.hi⟩
  let f : OwnerShape.Span := ⟨t.field.lo,t.field.hi⟩
  let a : OwnerShape.Span := ⟨t.argument.lo,t.argument.hi⟩
  let chain : OwnerShape.Tree := .node .chain w [
    .node .paren r [],.node .field f [],.node .argument a [.node .chain a [.node .paren a []]]]
  ⟨path,raw,[.node true (.node .other w [.node .bindingBody w [chain]])],some []⟩

def mock (path : String) (raw : Bytes) (p : FieldPacket) (lexOrd : Nat := 21) : Acquired :=
  let snap := synthetic path raw p
  ⟨[⟨path,lexOrd,p.window⟩],⟨1,0,0,path,raw⟩,⟨1,snap.entries⟩,⟨1,snap.recovery⟩⟩


def err : Except FullGateFailure FullLocated → Option FullGateFailure
  | .ok _ => none
  | .error x => some x

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected C661 and C662 fixture directories")
  let p : System.FilePath := ⟨a⟩
  let q : System.FilePath := ⟨b⟩
  for (dir,path,goodSpelling) in [
    (p,"entry.yu",true), (p,"reserved-argument.yu",false),
    (q,"field-if.yu",true),(q,"field-if-with-reserved-argument.yu",false)
  ] do
    let raw := (← IO.FS.readBinFile (dir/path)).data.toList
    let query : OccurrenceQuery := ⟨path,21⟩
    let files : List OriginalPayload := [⟨path,raw⟩]
    let some plan := fixedSourcePlan raw | throw (IO.userError "expected geometry")
    let held := mock path raw plan
    let unknown := {held with recoveries := ⟨1,none⟩}
    let tag := if goodSpelling then .snapshotUnavailable else .rejectedSpelling
    check s!"{path}: clean shape and unavailable recovery cannot confuse spelling or snapshot status"
      (err (diagnoseFull files query unknown) == some tag &&
       (diagnoseOk (diagnoseFull files query held)).isSome == goodSpelling &&
       diagnoseOk (diagnoseFull files query unknown) == acquireFull files query unknown)
    if path == "entry.yu" then
      let wrong := { held with packSites := [⟨path, 21, ⟨0,0⟩⟩] }
      let noTree := { held with roots := ⟨1,[]⟩ }
      check "duplicate or absent original is above syntax and capture in modeled order"
        (err (diagnoseFull (files++files) query held) == some .originalNotUnique &&
         err (diagnoseFull [] query held) == some .originalNotUnique)
      check "same category distinguishes a broken root from a distinct lexical byte window"
        (err (diagnoseFull files query noTree) == some .treeDoesNotMatch &&
         err (diagnoseFull files query wrong) == some .windowDoesNotMatch)
      check "wrong lexical occurrence is not reported as parser unavailability"
        (err (diagnoseFull files {query with ordinal := 99} unknown) == some .lexicalSiteNotUnique)
