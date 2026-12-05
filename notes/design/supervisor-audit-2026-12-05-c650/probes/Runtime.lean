import Yulang.GeneralDeclarativeI65I74SurfaceA2I133FullInert650

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

private def require (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ label) else throw (IO.userError label)

private def readFile (dir name path : String) : IO OriginalFile :=
  return ⟨path, ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

private def occurrence (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path, (((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

private def textAt (files : List OriginalFile) (n : NameWindow) : Option String := do
  let f ← files.find? (·.path == n.site.path)
  String.fromUTF8? (f.bytes.extract n.site.lo n.site.hi)

-- Coordinates are offsets in the physical UTF-8 fixtures, with zero-based blocks.
-- The spare file has a multibyte body in block 0 and, for extra cases, another
-- multibyte body before the unexpected implementing method in block 1.
private def cases : List (String × MethodFault) := [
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

private def tier : Pilot648 → String
  | .role _ _ tr => if tr.selected.any (·.path == "winner.yu") then "role" else "other role"
  | .upper (.upper (.field ..)) _ _ => "field"
  | .upper (.upper (.companion ..)) _ _ => "companion"
  | _ => "other upper"

private def clean (files : List OriginalFile) (q : OriginalOccurrence)
    (want : String) : IO Pilot648 := do
  let some old := runPilot648 files q | throw (IO.userError ("old clean: " ++ want))
  require (want ++ " clean baseline keeps exact report, wire and trace")
    (tier old == want && readMethodFaults files q == some [] &&
      runPilot650 files q == some (.resolved old) &&
      checkPilot650 files q (.resolved old))
  return old

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let entry ← readFile dir "entry" "entry.yu"
  let winner ← readFile dir "winner" "winner.yu"
  let good ← readFile dir "clean" "spare.yu"
  let q := occurrence entry
  let baseline ← clean [entry,winner,good] q "role"
  let unloaded ← readFile dir "unloaded-entry" "entry.yu"
  let uq := occurrence unloaded
  let unloadedBaseline ← clean [unloaded,winner,good] uq "role"

  for (label, expected) in cases do
    let bad ← readFile dir label "spare.yu"
    let files := [entry,winner,bad]
    let output := runPilot650 files q
    require (label ++ " exact diagnostics on unused child: " ++
        (if output == some (.staticRejected [expected]) then "file, block, UTF-8" else reprStr output))
      (output == some (.staticRejected [expected]) &&
        checkPilot650 files q (.staticRejected [expected]) &&
        [expected.role,expected.implementation,expected.signature,expected.method].all
          (fun n => textAt files n == some n.name))
    require (label ++ " cannot propose a role result alongside the fault")
      (!checkPilot650 files q (.resolved baseline))
    require (label ++ " unloaded preserves exact role result")
      (readMethodFaults [unloaded,winner,bad] uq == some [] &&
        runPilot650 [unloaded,winner,bad] uq == some (.resolved unloadedBaseline))

  let bad ← readFile dir "1-my-extra" "spare.yu"
  let d ← match readMethodFaults [entry,winner,bad] q with
    | some [d] => pure d
    | _ => throw (IO.userError "unexpected mutation setup")
  let twin ← readFile dir "1-my-extra" "twin.yu"
  let f := d.method
  let i := d.implementation
  let files := [entry,winner,bad,twin]
  let variants : List (String × MethodFault) := [
    ("file", {d with method := {f with site := {f.site with path := "winner.yu"}}}),
    ("ordinal", {d with implementation := {i with site := {i.site with row := 0}}}),
    ("span", {d with method := {f with site := {f.site with lo := f.site.lo - 1}}}),
    ("name", {d with method := {f with name := "audit"}}),
    ("kind", {d with kind := .missing}),
    ("unloaded identical file", {d with
      implementation := {i with site := {i.site with path := twin.path}},
      method := {f with site := {f.site with path := twin.path}}})]
  require "adding a byte-identical unloaded twin keeps the genuine packet"
    (checkPilot650 files q (.staticRejected [d]))
  for (label, forged) in variants do
    require ("checker rejects mutation " ++ label)
      (forged != d && !checkPilot650 files q (.staticRejected [forged]))
  require "forged unloaded windows still extract the original names"
    (variants.getLast?.any (fun v => textAt files v.2.implementation == some i.name &&
      textAt files v.2.method == some f.name))
  require "only exact packet multiplicity is accepted"
    (!checkPilot650 files q (.staticRejected []) && !checkPilot650 files q (.staticRejected [d,d]))

  let wrongOnly ← readFile dir "wrong-only" "spare.yu"
  let both := [entry,winner,wrongOnly]
  let some (.staticRejected [miss, extra]) := runPilot650 both q
    | throw (IO.userError "wrong-only method must trigger two faults")
  require "same impl has both faults in canonical order, with no omissions"
    (miss.kind == .missing && extra.kind == .unexpected &&
      miss.implementation == extra.implementation &&
      miss.signature.name == "audit" && extra.method.name == "wrong" &&
      checkPilot650 both q (.staticRejected [miss,extra]) &&
      !checkPilot650 both q (.staticRejected [extra,miss]) &&
      !checkPilot650 both q (.staticRejected [miss]) &&
      runPilot650 both.reverse q == some (.staticRejected [miss,extra]))

  for (name, answer) in [("default","role"),("binary-default","role")] do
    let fallback ← readFile dir name "spare.yu"
    let _ ← clean [entry,winner,fallback] q answer
    IO.println ("PASS declared " ++ name ++ " fills the missing method")
  let helper ← readFile dir "helper" "spare.yu"
  let fault := readMethodFaults [entry,winner,helper] q
  require "same-name helper leaves the required method missing"
    (fault.any fun ds => match ds with
      | [missing] => missing.kind == .missing && missing.signature.name == "audit" &&
          missing.implementation.site.path == "spare.yu"
      | _ => false)

  for (name, winningFile) in [("field","winner"),("companion","companion-winner")] do
    let caller ← readFile dir (name ++ "-entry") "entry.yu"
    let competing ← readFile dir winningFile "winner.yu"
    let cq := occurrence caller
    let previous ← clean [caller,competing,good] cq name
    let invalid := [caller,competing,bad]
    let result := runPilot650 invalid cq
    require (name ++ " result is blocked by the loaded fault")
      (result.any (fun out => match out with
        | .staticRejected [fault] => fault.kind == .unexpected &&
            fault.method == d.method && checkPilot650 invalid cq out
        | _ => false) && !checkPilot650 invalid cq (.resolved previous))

  let bytes := ByteArray.mk #[255,254,192,10]
  for (caller, site, bundle) in [(unloaded,uq,[unloaded,winner,bad]),
      (entry,q,[entry,winner,bad,twin])] do
    let path := if site == uq then "spare.yu" else "twin.yu"
    let changed := replacePayload bundle path bytes
    require (caller.path ++ ": genuinely changed unloaded payload at " ++ path)
      (bundle.map (·.path) == changed.map (·.path) &&
        (bundle.find? (·.path == path)).any (fun f => f.bytes != bytes) &&
        (changed.find? (·.path == path)).any (fun f => f.bytes == bytes) &&
        readMethodFaults bundle site == readMethodFaults changed site &&
        (runPilot650 bundle site).isSome &&
        runPilot650 bundle site == runPilot650 changed site)
  let opened := replacePayload [entry,winner,bad] "spare.yu" bytes
  require "same payload replacement at a loaded path changes the result"
    ((runPilot650 opened q).isNone && (runPilot650 [entry,winner,bad] q).isSome)
  let alternative : OriginalFile := ⟨"winner/mod.yu", bytes⟩
  require "adding an alternative target path changes a real loader guard"
    ((runPilot650 ([unloaded,winner,good,alternative]) uq).isNone)

  let outside ← readFile dir "outside-clean" "spare.yu"
  let falseSide := [entry,winner,outside]
  require "false iff side has a successful static scan and no output"
    (readMethodFaults falseSide q == some [] && (runPilot650 falseSide q).isNone &&
      !checkPilot650 falseSide q (.resolved baseline))
  require "wrong ordinal cannot produce the genuine packet"
    (!checkPilot650 [entry,winner,bad] ⟨q.path,q.row - 1⟩ (.staticRejected [d]))

  for label in ["child-local","child-role"] do
    let unsupported ← readFile dir label "spare.yu"
    require (label ++ " is outside the packer before diagnostics")
      ((lexicalPack [entry,winner,unsupported] q).isNone &&
        (runPilot650 [entry,winner,unsupported] q).isNone)
  let entryText := (String.fromUTF8? entry.bytes).getD ""
  let noCallText := entryText.replace
    "my answer = ({slot: wind released}).render (cobalt::blue)" "my answer = true"
  let noCall := {entry with bytes := noCallText.toUTF8}
  require "a terminal ordinal with no call still admits the global fault"
    (runPilot650 [noCall,winner,bad] q == some (.staticRejected [d]))
