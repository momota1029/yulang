import Space662
import Joint662
import OperatorEnvelope661

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Observer662 I137Header662

private def pass (msg : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

private def load (dir name path : String) : IO OriginalFile :=
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

private def checked (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault) : Bool :=
  runSealed662 files q == some (.staticRejected ds) && checkSealed662 files q (.staticRejected ds)

private def fixtureQ (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,(((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

private def checkSpans (files : List OriginalFile) (q : OriginalOccurrence)
    (lo hi : Nat) (t : Three) : Bool :=
  match predict662 files q with
  | some w => decide (w.original = ⟨q.path,q.row,lo,hi⟩ ∧ w.spans = t)
  | none => false

private def chainBody (t : Three) : List Node :=
  [.branch .chain ⟨t.recv.lo,t.arg.hi⟩ [
    .branch .parens t.recv [], .branch .field t.field [],
    .branch .mlargument t.arg [.branch .chain t.arg [.branch .parens t.arg []]]]]

private def goodOwner (t : Three) : I137Observer662.Binding := ⟨63,1145,chainBody t⟩
private def brokenOwners (t : Three) : List I137Observer662.Binding :=
  [⟨63,1145,[.branch .chain ⟨t.recv.lo,t.field.hi⟩ [
    .branch .parens t.recv [],.branch .field t.field []]]⟩,
   ⟨64,1188,[.branch .chain t.arg [
    .branch .mlargument t.arg [.branch .chain t.arg [.branch .parens t.arg []]]]]⟩]

def main (args : List String) : IO Unit := do
  let [old,new] := args | throw (IO.userError "expected two exact fixture directories")
  let winner ← load old "winner" "winner.yu"
  let companion ← load old "companion-winner" "winner.yu"
  let spare ← load old "1-my-extra" "spare.yu"
  let clean ← load old "clean" "spare.yu"
  let entry ← load old "entry" "entry.yu"
  let full (e : OriginalFile) := [e,winner,spare]
  let q := fixtureQ entry
  let some (.staticRejected ds) := runPilot661 (full entry) q |
    throw (IO.userError "expected original exact ordered static fault")
  let t : Three := ⟨⟨1157,1180⟩,⟨1180,1187⟩,⟨1188,1202⟩⟩

  pass "original reused exact packet and expected UTF-8 windows"
    (q.row == 21 && checkSpans (full entry) q 1145 1202 t && checked (full entry) q ds)
  for (name,lo,hi,spans) in [
      ("extra-space",1145,1203, (⟨⟨1158,1181⟩,⟨1181,1188⟩,⟨1189,1203⟩⟩ : Three)),
      ("utf8-prefix",1148,1205,⟨⟨1160,1183⟩,⟨1183,1190⟩,⟨1191,1205⟩⟩),
      ("unselectable",1145,1211,⟨⟨1157,1180⟩,⟨1180,1196⟩,⟨1197,1211⟩⟩)] do
    let e ← load old name entry.path
    pass (name ++ ": original packet and actual byte windows retained")
      (checkSpans (full e) q lo hi spans && checked (full e) q ds)
  for name in ["no-call","line-comment","open-block-comment","reserved-argument"] do
    let e ← load old name entry.path
    pass (name ++ ": no expected syntax windows, no output, packet rejected")
      ((predict662 (full e) q).isNone && (runSealed662 (full e) q).isNone &&
       !checkSealed662 (full e) q (.staticRejected ds))
  let field ← load old "field-entry" entry.path
  let nominal ← load old "companion-entry" entry.path
  pass "known field and companion source shapes retain expected-window predictions"
    ((predict662 (full field) (fixtureQ field)).isSome &&
     (predict662 [nominal,companion,spare] (fixtureQ nominal)).isSome)

  let quoted ← load new "quoted-punctuation" entry.path
  pass "UTF-8 literal containing ). cannot steal the outer closing parenthesis"
    (checkSpans (full quoted) (fixtureQ quoted) 1145 1211
      ⟨⟨1157,1188⟩,⟨1188,1195⟩,⟨1196,1211⟩⟩)
  let distinct ← load new "distinct-owners" entry.path
  pass "two source bindings on one line: no source-owned terminal triple"
    ((predict662 (full distinct) (fixtureQ distinct)).isNone &&
     (runSealed662 (full distinct) (fixtureQ distinct)).isNone)

  let late ← load new "late-operator" entry.path
  let early ← load new "early-operator" entry.path
  let erased ← load new "comment-modifier" entry.path
  pass "late plus declaration stays past the source seal; early/control-comment variants are excluded"
    (sealedInput (full late) (fixtureQ late) && !(sealedInput (full early) (fixtureQ early)) &&
     !(sealedInput (full erased) (fixtureQ erased)))
  pass "old line-head heuristic misses modifier comment spelling"
    (flagsOperatorHeader "pub infix (+) 5.0.0 5.0.1 = body" &&
     !flagsOperatorHeader "pub /*gap*/ infix (+) 5.0.0 5.0.1 = body")
  let punct := [⟨entry.path,"not a source file".toUTF8⟩]
  pass "missing or duplicate original entry path cannot mint source windows"
    ((predict662 [winner,spare] q).isNone &&
     (predict662 (full entry ++ punct) q).isNone)

  let cleanBundle := [entry,winner,clean]
  let garbage := ByteArray.mk #[255,254,192,10]
  let unused : OriginalFile := ⟨"unused.yu","my spare = true\n".toUTF8⟩
  let garbageAudit := replacePayload (full entry ++ [unused]) unused.path garbage
  let garbageClean := replacePayload (cleanBundle ++ [unused]) unused.path garbage
  pass "unused invalid UTF-8 leaves exact diagnostic and original expectations alone"
    (checked garbageAudit q ds && checkSpans garbageAudit q 1145 1202 t)
  let some (.resolved ans) := runPilot661 cleanBundle q |
    throw (IO.userError "expected normal resolution")
  pass "successful answer, trace and wire unchanged with and without unread garbage"
    (runSealed662 cleanBundle q == some (.resolved ans) &&
     runSealed662 garbageClean q == some (.resolved ans))

  let model := [goodOwner t]
  let cmp (bind : List I137Observer662.Binding) (rec : Option (List Recovery)) :=
    comparePredicted662 (full entry) q bind rec
  pass "synthetic CST: one same-owner match accepted; absent recovery projection rejected"
    (cmp model (some []) && !(cmp model none))
  pass "synthetic CST: two owners or duplicate exact anchors cannot contribute one owner"
    (!(cmp (brokenOwners t) (some [])) &&
     !(cmp (model ++ [⟨64,1145,[]⟩]) (some [])))
  pass "synthetic CST: unrelated positive range at left boundary is not counted"
    (cmp model (some [⟨some 62,⟨1144,1145⟩⟩]))
  pass "synthetic CST: exact zero-width recovery at either boundary is counted"
    (!(cmp model (some [⟨none,⟨1145,1145⟩⟩])) &&
     !(cmp model (some [⟨none,⟨1202,1202⟩⟩])))
  pass "synthetic CST: a same-owner recovery outside the physical target still rejects"
    (!(cmp model (some [⟨some 63,⟨1203,1204⟩⟩])) &&
      cmp model (some [⟨some 64,⟨1203,1204⟩⟩]))

  let status (bind : List I137Observer662.Binding) (rec : Option (List Recovery)) :=
    comparisonStatus662 (full entry) q bind rec
  pass "observer keeps unavailable, no-owner, mismatched-window and recovery outcomes distinct"
    (decide (status model none = .unavailable ∧
      status (brokenOwners t) (some []) = .noSingleOwner ∧
      status [goodOwner {t with field := ⟨1180,1186⟩}] (some []) = .wrongWindows ∧
      status model (some [⟨none,⟨1202,1202⟩⟩]) = .localRecovery ∧
      status model (some []) = .matched))
  let reserved ← load old "reserved-argument" entry.path
  pass "out-of-scope keeps its own status even if observer is unavailable"
    (decide (comparisonStatus662 (full reserved) q model none = .outsideFragment))
  pass "joint observation cannot authorize a reordered/duplicated old diagnostic list"
    (combinedAudit662 (full entry) q ds model (some []) &&
     !combinedAudit662 (full entry) q (ds ++ ds) model (some []))
  pass "joint observation preserved when unloaded bytes are replaced"
    (combinedAudit662 garbageAudit q ds model (some []))

  let some text := String.fromUTF8? entry.bytes | throw (IO.userError "entry UTF-8")
  let oldCall := "my answer = ({slot: wind released}).render (cobalt::blue)"
  let mut tested := 0
  for a in [" ","  ","\t"] do
    for b in [" "," \t","\t  "] do
      for c in [" ","  ","\t\t"] do
        let hdr := "my answer" ++ a ++ "= "
        let recv := "({slot:" ++ b ++ "wind released})"
        let fld := ".render"
        let arg := "(cobalt::blue)"
        let terminal := hdr ++ recv ++ fld ++ c ++ arg
        let e : OriginalFile := ⟨entry.path,(text.replace oldCall terminal).toUTF8⟩
        let a := 1145 + hdr.utf8ByteSize
        let b := a + recv.utf8ByteSize
        let c0 := b + fld.utf8ByteSize
        let d := c0 + c.utf8ByteSize
        let e0 := d + arg.utf8ByteSize
        unless checkSpans (full e) q 1145 e0 ⟨⟨a,b⟩,⟨b,c0⟩,⟨d,e0⟩⟩ &&
            checked (full e) q ds do
          throw (IO.userError ("spacing grid failed at " ++ reprStr terminal))
        tested := tested + 1
  pass "27 horizontal spacing combinations preserve all exact child spans and the same diagnostic"
    (tested == 27)
