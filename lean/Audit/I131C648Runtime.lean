import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Pilot648

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

def readSample (dir : String) (name path : String) : IO OriginalFile := do
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

def outcome648 : Option Pilot648 → String
  | none => "out-of-pilot"
  | some (.upper ..) => "upper"
  | some (.role r _ o) =>
    match r.election with
    | none => "no-match"
    | some .ambiguous => "ambiguous"
    | some .rejectedK2 => "K2"
    | some (.kept _) => "chosen:" ++ (o.selected.map (·.path)).getD "missing"

def slice648 (files : List OriginalFile) (p : FileSite) : Option String := do
  let f ← files.find? (fun f => f.path == p.path)
  String.fromUTF8? (f.bytes.extract p.lo p.hi)

def expect648 (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ name) else throw (IO.userError ("FAIL " ++ name))

def main (args : List String) : IO Unit := do
  let dir := args.headD "../notes/design/i131-c648/fixtures"
  let source := readSample dir
  let safe ← source "safe-our" "safe.yu"
  let pub ← source "safe-pub" "safe.yu"
  let privateImpl ← source "safe-my" "safe.yu"
  let second ← source "second" "second.yu"
  let looping ← source "looping" "looping.yu"
  let released ← source "released" "released.yu"
  let types ← source "types" "types.yu"
  let same ← source "same" "same.yu"
  let twin ← source "safe-our" "twin.yu"
  let reached ← source "reached" "reached.yu"
  let nestedgood ← source "nestedgood" "nestedgood.yu"
  let nestedother ← source "nestedother" "nestedother.yu"
  let directgood ← source "directgood" "directgood.yu"
  let directother ← source "directother" "directother.yu"
  let test := fun name q children expected => do
    let entry ← source ("entry-" ++ name) "entry.yu"
    let files := entry :: children
    let out := runPilot648 files ⟨"entry.yu",q⟩
    expect648 (name ++ " expected " ++ expected ++ " got " ++ outcome648 out)
      (outcome648 out == expected)
    return (files,out)
  let (files,selected) ← test "safe" 16 [safe,second,looping,twin] "chosen:safe.yu"
  let _ ← test "safe" 16 [pub] "chosen:safe.yu"
  let _ ← test "safe" 16 [privateImpl] "no-match"
  let _ ← test "unloaded" 15 [safe] "no-match"
  let _ ← test "both" 17 [safe,second] "ambiguous"
  let _ ← test "both-reversed" 17 [safe,second] "ambiguous"
  let _ ← test "k2" 17 [safe,looping] "K2"
  let _ ← test "k2-reversed" 17 [safe,looping] "K2"
  let loopingBytes ← source "looping-my" "looping.yu"
  let _ ← test "k2" 17 [safe,loopingBytes] "chosen:safe.yu"
  let _ ← test "safe" 16 [safe,safe] "out-of-pilot"
  let _ ← test "safe" 16 [safe,{safe with path := "safe/mod.yu"}] "out-of-pilot"
  let badPrivate ← source "safe-my-malformed" "safe.yu"
  let _ ← test "safe" 16 [badPrivate] "out-of-pilot"
  let _ ← test "same-role" 17 [safe,same] "ambiguous"
  let callerA ← source "entry-scope-a" "callerA.yu"
  let callerB ← source "entry-scope-b" "callerB.yu"
  let callerFiles := [callerA,callerB,safe,second]
  let sameA := runPilot648 callerFiles ⟨"callerA.yu",16⟩
  let sameB := runPilot648 callerFiles ⟨"callerB.yu",16⟩
  expect648 "same bundle, equally numbered calls, different actual scopes"
    (outcome648 sameA == "chosen:safe.yu" && outcome648 sameB == "chosen:second.yu")
  let _ ← test "kernel" 16 [nestedgood,nestedother] "chosen:nestedgood.yu"
  let _ ← test "kernel-k2" 16 [directgood,directother] "K2"
  let (reachedFiles,reachedResult) ← test "reached" 16 [reached] "K2"
  let some (.role _ _ rt) := reachedResult | throw (IO.userError "consumer where not reached")
  let [rs] := rt.seats | throw (IO.userError "consumer where seat not found")
  let [whereUse] := rs.whereUses | throw (IO.userError "consumer where has no qualified origin")
  expect648 "reached consumer where points to original loaded impl"
    (whereUse.path == "reached.yu" &&
      slice648 reachedFiles whereUse == some "    where Probe('a, rose)")
  let (childFiles,childResult) ← test "where" 16 [safe,released] "chosen:safe.yu"
  let _ ← test "where-unloaded" 15 [safe,released] "out-of-pilot"
  let (useFiles,bound) ← test "use" 17 [safe,types] "chosen:safe.yu"
  let _ ← test "use-missing" 16 [safe,types] "out-of-pilot"
  let _ ← test "use-wrong" 17 [safe,types] "out-of-pilot"
  let (upperFiles,upper) ← test "upper-field" 17 [looping] "upper"
  let (_,companion) ← test "upper-companion" 18 [looping] "upper"
  let (_,collision) ← test "upper-collision" 18 [looping] "upper"
  let some (.upper (.upper (.field ..)) (.upper ..) u) := upper |
    throw (IO.userError "upper priority fell through")
  expect648 "upper selection survives loaded K2 impl"
    (u.members.length == 1 && u.retained.length == 4 &&
      (u.useSite.bind (slice648 upperFiles)) == some "prepared")
  let some (.upper (.upper (.companion ..)) (.upper ..) _) := companion |
    throw (IO.userError "companion not kept")
  let some (.upper (.upperAmbiguous ..) .noConsumerWire w) := collision |
    throw (IO.userError "upper collision did not terminate")
  expect648 "upper collision has both origins and no role wire"
    (w.members.length == 2 && w.retained.isEmpty && w.useSite.isNone)
  let some (.role _ _ t) := bound | throw (IO.userError "use did not resolve")
  let [("seed",seed)] := t.bindings | throw (IO.userError "wrong nominal binding")
  expect648 "explicit use binds actual child export"
    (seed.path == "types.yu" && slice648 useFiles seed == some "pub enum seed = one")
  let some (.role r w tr) := selected | throw (IO.userError "role not available")
  let [o] := tr.seats | throw (IO.userError "wrong tape")
  expect648 "exact provenance with multibyte method body"
    (o.implementation.path == "safe.yu" && o.declaration.path == "entry.yu" &&
      slice648 files o.body == some "\"別ファイル UTF-8 🦊\"")
  let q := ⟨"entry.yu",16⟩
  expect648 "good full claim" (checkPilot648 files q (.role r w tr))
  expect648 "forged foreign origin at equal row rejected"
    (!(checkPilot648 files q (.role r w {tr with
      seats := [{o with implementation := {o.implementation with path := "twin.yu"}}]})))
  expect648 "load-set insertion rejected"
    (!(checkPilot648 files q (.role r w {tr with
      visibleImpls := tr.visibleImpls ++ [{o.implementation with path := "looping.yu"}]})))
  expect648 "visible winning impl omitted rejected"
    (!(checkPilot648 files q (.role r w {tr with seats := [],selected := none})))
  expect648 "wrong file and occurrence rejected"
    ((runPilot648 files ⟨"safe.yu",18⟩).isNone &&
      (runPilot648 files ⟨"entry.yu",15⟩).isNone)
  let some (.role cr cw ct) := childResult | throw (IO.userError "producer child missing")
  expect648 "producer where child reuses direct entry scope and exact original bytes"
    (ct.right.implementation.path == "released.yu" && ct.right.holder.path == "entry.yu" &&
      ct.right.ty.path == "released.yu" && ct.right.body.path == "released.yu" &&
      slice648 childFiles ct.right.ty == some "azure" &&
      slice648 childFiles ct.right.body == some "\"子ファイル供給 🦊\"")
  expect648 "producer child cross-file span mutation rejected"
    (!(checkPilot648 childFiles q (.role cr cw {ct with
      right := {ct.right with body := {ct.right.body with path := "entry.yu"}}})))
