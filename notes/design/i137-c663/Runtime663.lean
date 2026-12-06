import PrefixWindows663

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Observer662

private def pass (msg : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

private def load (dir fixture path : String) : IO OriginalFile := do
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ fixture ++ ".yu")⟩

private def fixtureQ (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,(((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

private def terminalPrefix (src : String) : String :=
  String.intercalate "\n" ((src.splitOn "\n").dropLast.dropLast) ++ "\n"

private def synthOwner (o : Expected662) : I137Observer662.Binding :=
  let t := o.spans
  ⟨63,o.original.lo,[.branch .chain ⟨t.recv.lo,t.arg.hi⟩ [
    .branch .parens t.recv [],.branch .field t.field [],
    .branch .mlargument t.arg [.branch .chain t.arg [.branch .parens t.arg []]]]]⟩

def main (args : List String) : IO Unit := do
  let [dir,older,extras] := args | throw (IO.userError "expected C661 C662 C663 fixture directories")
  let winner ← load dir "winner" "winner.yu"
  let companion ← load dir "companion-winner" "winner.yu"
  let spare ← load dir "1-my-extra" "spare.yu"
  let entry ← load dir "entry" "entry.yu"
  let orig := [entry,winner,spare]
  let q := fixtureQ entry
  let origWindow : Three := ⟨⟨1157,1180⟩,⟨1180,1187⟩,⟨1188,1202⟩⟩
  let some o := guardedPrediction663 orig q | throw (IO.userError "expected archived source")
  pass "archived source and exact three windows retained" (q.row == 21 && o.spans == origWindow)
  let bs := [synthOwner o]
  pass "synthetic owner projections still distinguish clean/absent recovery"
    (compareGuarded663 orig q bs (some []) && !compareGuarded663 orig q bs none)
  for label in ["entry","extra-space","utf8-prefix","unselectable","field-entry","companion-entry"] do
    let src ← load dir label entry.path
    let files := [src, if label == "companion-entry" then companion else winner, spare]
    let q' := fixtureQ src
    let was := predict662 files q'
    pass (label ++ ": original acquisition unchanged")
      (was.isSome && guardedPrediction663 files q' == was)
  for label in ["no-call","line-comment","open-block-comment","reserved-argument"] do
    let src ← load dir label entry.path
    pass (label ++ ": no original window prediction")
      ((guardedPrediction663 [src,winner,spare] (fixtureQ src)).isNone)
  let quoted ← load older "quoted-punctuation" entry.path
  let q' := fixtureQ quoted
  let files := [quoted,winner,spare]
  pass "embedded UTF-8 and punctuation retained"
    ((guardedPrediction663 files q').map (·.spans) ==
      some (⟨⟨1157,1188⟩,⟨1188,1195⟩,⟨1196,1211⟩⟩ : Three))
  for (label,wants) in [("single-escaped-quote",false),("escape-before-close",true),
                       ("plain-escape",true),("unicode-escape",false),
                       ("dash-doc",false)] do
    let src ← load extras label entry.path
    let s := ((String.fromUTF8? src.bytes).getD "")
    let pre := (terminalPrefix s).toList
    pass (label ++ ": scope changes only the guarded prefix admission")
      (I137Prefix661.incomingRoot pre && I137Prefix663.incomingRootScoped pre == wants)
    let files := [src,winner,spare]
    let q' := fixtureQ src
    let old := predict662 files q'
    let refined := guardedPrediction663 files q'
    IO.println s!"CONTROL {label}: previous full prediction {old.isSome}; new {refined.isSome}"
    if old.isSome then
      pass (label ++ ": compare exact acquired source guard") (refined.isSome == wants)
    else
      pass (label ++ ": bundle pack already outside; no stronger claim") refined.isNone
  let noGap ← load extras "adjacent" entry.path
  pass "removing the gap gives no terminal ML prediction"
    ((guardedPrediction663 [noGap,winner,spare] (fixtureQ noGap)).isNone)
  let tab ← load extras "tabs" entry.path
  let q' := fixtureQ tab
  pass "tab runs keep strict source windows; no space normalization"
    ((guardedPrediction663 [tab,winner,spare] q').map (·.spans) ==
      some (⟨⟨1159,1182⟩,⟨1182,1189⟩,⟨1191,1205⟩⟩ : Three))
