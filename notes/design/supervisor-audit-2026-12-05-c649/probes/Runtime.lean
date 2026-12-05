import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

private def require (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ name) else throw (IO.userError ("FAIL " ++ name))

private def file (path text : String) : OriginalFile := ⟨path, text.toUTF8⟩

private def entry (path : String) (directives : List String) (body : String) :
    OriginalFile × OriginalOccurrence :=
  let header := String.join (directives.map (· ++ "\n\n"))
  let bytes := header ++ body
  let row := (bytes.splitOn "\n\n").length
  (file path bytes, ⟨path, row⟩)

private def status : Option Pilot648 → String
  | none => "outside"
  | some (.role r _ t) =>
    match r.election with
    | none => "no candidate"
    | some .rejectedK2 => "K2"
    | some .ambiguous => "role ambiguity"
    | some (.kept _) => "selected " ++ (t.selected.map (·.path)).getD "(missing)"
  | some (.upper (.upper (.field ..)) (.upper ..) _) => "field"
  | some (.upper (.upper (.companion ..)) (.upper ..) _) => "companion"
  | some (.upper (.upperAmbiguous ..) .noConsumerWire _) => "upper ambiguity"
  | some _ => "unexpected report/wire"

private def expect (name expected : String) (bundle : List OriginalFile)
    (q : OriginalOccurrence) : IO (Option Pilot648) := do
  let out := runPilot648 bundle q
  let observed := status out
  require (name ++ " [" ++ observed ++ "]") (observed == expected)
  if let some c := out then
    unless checkPilot648 bundle q c do
      throw (IO.userError ("runner/checker disagree: " ++ name))
  return out

private def originalText (files : List OriginalFile) (site : FileSite) : Option String := do
  let f ← files.find? (·.path == site.path)
  String.fromUTF8? (f.bytes.extract site.lo site.hi)

def main (args : List String) : IO Unit := do
  let [fixtures] := args | throw (IO.userError "expected the fixture directory")
  let read := fun name => IO.FS.readFile (fixtures ++ "/" ++ name ++ ".yu")
  let body ← read "caller"
  let spelling ← read "left"
  let left := file "left.yu" spelling
  let twin := file "twin.yu" spelling
  let right := file "right.yu" (← read "right")
  let danger := file "recursive.yu" (← read "recursive")
  let (a, qa) := entry "alpha.yu" ["mod left;"] body
  let (b, qb) := entry "beta.yu" ["mod twin;"] body
  let sameBundle := [a, b, left, twin, right, danger]
  let some (.role ar aw aTrace) ← expect "caller alpha" "selected left.yu" sameBundle qa
    | throw (IO.userError "missing alpha output")
  let some (.role br bw bt) ← expect "caller beta" "selected twin.yu" sameBundle qb
    | throw (IO.userError "missing beta output")
  let [al] := aTrace.seats | throw (IO.userError "missing alpha consumer seat")
  let [bl] := bt.seats | throw (IO.userError "missing beta consumer seat")
  let utf8 := some "\"監査 λ 🦉\""
  require "same local ordinal, offsets and bytes, distinct file-qualified origins"
    (qa.row == qb.row && al.implementation.row == bl.implementation.row &&
      al.body.lo == bl.body.lo && al.body.hi == bl.body.hi && al.body.path != bl.body.path &&
      al.declaration.path == a.path && bl.declaration.path == b.path &&
      originalText sameBundle al.body == utf8 && originalText sameBundle bl.body == utf8)
  require "forged implementation/body paths at identical bytes rejected"
    (!checkPilot648 sameBundle qa
      (.role ar aw {aTrace with seats := [{al with implementation := bl.implementation, body := bl.body}]}))
  require "borrowed full claim from another caller rejected"
    (!checkPilot648 sameBundle qa (.role br bw bt))

  let (noneEntry, qnone) := entry "alpha.yu" [] body
  let _ ← expect "unloaded visible-looking bytes excluded" "no candidate"
    [noneEntry, left, right, danger] qnone
  let (pubEntry, qp) := entry "alpha.yu" ["mod right;"] body
  let _ ← expect "loaded same-band pub" "selected right.yu" [pubEntry, right] qp

  let privateSpelling := spelling.replace "our impl" "my impl"
  let hidden := file left.path privateSpelling
  require "our to my flip retains the exact inner our line"
    ((spelling.splitOn "\n").drop 1 == (privateSpelling.splitOn "\n").drop 1)
  let _ ← expect "loaded my impl with our member" "no candidate" [a, hidden] qa
  require "old claim rejected after our to my" (!checkPilot648 [a, hidden] qa (.role ar aw aTrace))

  let swapped := [a, b, {left with path := "twin.yu"}, {right with path := "left.yu"}]
  let some (.role _ _ swappedTrace) ← expect "swap paths of left and right" "selected left.yu" swapped qa
    | throw (IO.userError "missing swapped trace")
  let [swappedSeat] := swappedTrace.seats | throw (IO.userError "missing swapped seat")
  require "path swap changes original selected body and rejects stale claim"
    (originalText swapped swappedSeat.body == some "\"右側の候補\"" &&
      !checkPilot648 swapped qa (.role ar aw aTrace))
  let moved := [a, file left.path privateSpelling, {left with path := "parked.yu"}]
  let _ ← expect "move our impl to an unloaded file" "no candidate" moved qa
  require "old full claim rejected after moving public impl"
    (!checkPilot648 moved qa (.role ar aw aTrace))
  let changedSpelling := spelling.replace "監査 λ 🦉" "改変 λ 🦉"
  let changed := [a, file left.path changedSpelling]
  let some (.role cr cw ct) ← expect "different file set at same paths" "selected left.yu" changed qa
    | throw (IO.userError "missing changed output")
  require "borrowed wire alone rejected with current report and trace"
    (checkPilot648 changed qa (.role cr cw ct) && !checkPilot648 changed qa (.role cr aw ct))

  let (dup, qdup) := entry "alpha.yu" ["mod left;", "mod twin;"] body
  let _ ← expect "duplicate visible impls for one role" "role ambiguity" [dup, left, twin] qdup
  let (cross, qcross) := entry "alpha.yu" ["mod left;", "mod right;"] body
  let _ ← expect "safe candidates across roles" "role ambiguity" [cross, left, right, danger] qcross
  for names in [["mod left;", "mod right;", "mod recursive;"],
      ["mod recursive;", "mod right;", "mod left;"]] do
    let (k, qk) := entry "alpha.yu" names body
    let some (.role _ _ kt) ← expect ("K2 before cross-role ambiguity " ++ reprStr names)
      "K2" [k, left, right, danger] qk
      | throw (IO.userError "missing K2 trace")
    require "K2 has no selected dictionary" kt.selected.isNone

  let noLocal := body.replace "enum acorn = sprout\n\n" ""
  let (importer, qi) :=
    entry "alpha.yu" ["mod left;", "mod enums;", "use enums::acorn"] noLocal
  let enums := file "enums.yu" (← read "enums")
  let some (.role _ _ imported) ← expect "explicit use" "selected left.yu" [importer, left, enums] qi
    | throw (IO.userError "missing imported trace")
  let [("acorn", exported)] := imported.bindings | throw (IO.userError "unexpected use bindings")
  require "explicit use points to child enum bytes"
    (exported.path == "enums.yu" && originalText [importer, left, enums] exported ==
      some "pub enum acorn = sprout")
  let (collision, qcollision) :=
    entry "alpha.yu" ["mod left;", "mod enums;", "use enums::acorn"] body
  let _ ← expect "explicit use conflicts with own declaration" "outside"
    [collision, left, enums] qcollision
  let (noUse, qnoUse) := entry "alpha.yu" ["mod left;", "mod enums;"] noLocal
  let _ ← expect "loading alone does not bind explicit nominal name" "outside"
    [noUse, left, enums] qnoUse
  let extra := file "enums.yu" (← read "extra-export")
  let _ ← expect "spec coverage gap: unrelated public export" "outside" [importer, left, extra] qi
  let _ ← expect "spec coverage gap: our enum is visible in same band" "outside"
    [importer, left, file "enums.yu" "our enum acorn = sprout\n"] qi
  let _ ← expect "spec coverage gap: alpha-renamed child type variable" "outside"
    [importer, file left.path (spelling.replace "'a" "'acorn"), enums] qi

  let childBody := body.replace "impl Cool acorn\n\n" ""
  let (childEntry, qc) := entry "alpha.yu" ["mod left;", "mod release;"] childBody
  let child := file "release.yu" (← read "release")
  let some (.role _ _ released) ← expect "producer where uses caller-visible child"
    "selected left.yu" [childEntry, left, child] qc | throw (IO.userError "missing producer trace")
  require "nested where releases exact origin in caller-loaded file"
    (released.right.implementation.path == "release.yu" &&
      originalText [childEntry, left, child] released.right.ty == some "indigo" &&
      originalText [childEntry, left, child] released.right.body == some "\"右の供給 🌙\"")
  let (childUnloaded, qcu) := entry "alpha.yu" ["mod left;"] childBody
  let _ ← expect "producer where cannot borrow unloaded child" "outside"
    [childUnloaded, left, child] qcu
  let (privateUnaryEntry, qpu) := entry "alpha.yu" ["mod left;", "mod release;"] body
  let privateUnary := (← read "release").replace "our impl" "my impl"
  let _ ← expect "private unary impl is invisible" "selected left.yu"
    [privateUnaryEntry, left, file "release.yu" privateUnary] qpu
  let invalidUnary ← read "invalid-private-unary"
  let _ ← expect "spec defect: loaded private unary impl with undeclared method bypasses static guard"
    "selected left.yu" [privateUnaryEntry, left, file "release.yu" invalidUnary] qpu

  let fieldBody := body.replace "({box: coil released}).scan (amber::glow)"
    "({scan: \\z -> \"上の段\"}).scan (coil released)"
  let (f, qf) := entry "alpha.yu" ["mod recursive;"] fieldBody
  let upperDanger := file "recursive.yu"
    "pub impl Examine 'a ({around: 'b}):\n    our x.scan y = \"この段では読まない\"\n"
  let _ ← expect "field wins with a loaded dangerous role" "field" [f, upperDanger] qf
  let companionText ← read "companion"
  let clashBody := companionText ++ "\n" ++ (body.replace "({box: coil released}).scan (amber::glow)"
    "(lantern { scan: amber::glow }).scan ({box: coil released})")
  let (clash, qclash) := entry "alpha.yu" ["mod recursive;"] clashBody
  let some (.upper _ .noConsumerWire trace) ← expect "field/with collision" "upper ambiguity"
    [clash, upperDanger] qclash | throw (IO.userError "wrong upper collision")
  require "collision retains both exact member windows and no role wire"
    (trace.members.length == 2 &&
      trace.members.all (fun s => originalText [clash, upperDanger] s == some "scan") &&
      trace.retained.isEmpty)
  let companionBody := clashBody.replace "lantern { scan:" "lantern { other:"
  let (onlyComp, qcomp) := entry "alpha.yu" ["mod recursive;"] companionBody
  let _ ← expect "with wins with a loaded dangerous role" "companion"
    [onlyComp, upperDanger] qcomp

  let unrelated := "role Measure 'x 'y:\n    our x.measure: 'y -> str\n\n"
  let upperWithUnrelatedRole := fieldBody.replace "my coil" (unrelated ++ "my coil")
  let (unrelatedEntry, qur) := entry "alpha.yu" ["mod left;"] upperWithUnrelatedRole
  let privateMeasure := "my impl Measure 'a 'b:\n    our x.measure y = \"別のメソッド\"\n"
  let privateBundle := [unrelatedEntry, file left.path privateMeasure]
  require "unrelated private binary impl survives lexical packing but fails static guard"
    (((readEntry privateBundle qur.path).bind (packEntry · qur)).isSome &&
      (prepareEntry648 privateBundle qur).isNone)
  let _ ← expect "loaded private impl for unrelated method blocks upper envelope" "outside"
    privateBundle qur
  let _ ← expect "loaded visible impl for unrelated method blocks upper envelope" "outside"
    [unrelatedEntry, file left.path (privateMeasure.replace "my impl" "our impl")] qur
  let unrelatedRoleBody := body.replace "my coil" (unrelated ++ "my coil")
  let (unrelatedPrivate, qup) := entry "alpha.yu" ["mod left;", "mod privateMeasure;"] unrelatedRoleBody
  let measure := file "privateMeasure.yu" privateMeasure
  let _ ← expect "unrelated loaded private impl blocks role envelope too" "outside"
    [unrelatedPrivate, left, measure] qup
  let (unrelatedUnloaded, quu) := entry "alpha.yu" ["mod left;"] unrelatedRoleBody
  let _ ← expect "unloaded unrelated private impl cannot block role lookup" "selected left.yu"
    [unrelatedUnloaded, left, measure] quu

  let reachedCore := body.replace "    type witness\n" ""
    |>.replace "    type witness = list 'a::out\n" ""
    |>.replace "role Inspect 'x 'y:\n" "role Inspect 'x 'y:\n    type out\n"
    |>.replace "my coil" ("role InspectChild 'x 'y:\n    type out\n    our x.check: 'y -> str\n\nmy coil")
    |>.replace "({box: coil released}).scan (amber::glow)" "(amber::glow).scan ([coil released])"
  let whereImpl := "our impl Inspect amber (list 'a):\n    where InspectChild('a, amber)\n    type out = list 'a::out\n    our x.scan y = \"到達した where\"\n"
  let (reached, qr) := entry "alpha.yu" ["mod left;"] reachedCore
  let reachedBundle := [reached, file left.path whereImpl]
  let some (.role _ _ reachedTrace) ← expect "consumer where reaches K2 at caller" "K2"
    reachedBundle qr | throw (IO.userError "consumer where trace missing")
  let [reachedSeat] := reachedTrace.seats | throw (IO.userError "consumer where seat missing")
  let [whereSite] := reachedSeat.whereUses | throw (IO.userError "consumer where origin missing")
  require "consumer where origin is in the visible child"
    (whereSite.path == left.path &&
     originalText reachedBundle whereSite == some "    where InspectChild('a, amber)")
  let (unreached, qnr) := entry "alpha.yu" [] reachedCore
  let _ ← expect "unloaded consumer where never reaches K2" "outside"
    [unreached, file left.path whereImpl] qnr

  for name in ["leading", "trailing", "consecutive", "empty", "helper"] do
    let text ← read name
    let _ ← expect ("loaded file " ++ name) "outside" [a, file left.path text] qa
    let _ ← expect ("unloaded file " ++ name ++ " cannot change valid claim") "selected left.yu"
      [a, left, file (name ++ ".yu") text] qa
    pure ()
  let _ ← expect "leading LF on entry" "outside" [file a.path ("\n" ++
    (String.fromUTF8? a.bytes).getD ""), left] qa
  let _ ← expect "surplus trailing LF on entry" "outside" [file a.path
    ((String.fromUTF8? a.bytes).getD "" ++ "\n"), left] qa
  let (emptyLoaded, qe) := entry "alpha.yu" ["mod left;", "mod empty;"] body
  let _ ← expect "empty separate module loaded alongside a good impl" "outside"
    [emptyLoaded, left, file "empty.yu" (← read "empty")] qe
  let alternate := {left with path := "left/mod.yu"}
  let _ ← expect "spec layout left/mod.yu alone" "outside" [a, alternate] qa
  let _ ← expect "both module paths conflict" "outside" [a, left, alternate] qa
  pure ()
