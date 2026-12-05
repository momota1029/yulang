import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Goal650

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

private def expect (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ name) else throw (IO.userError ("FAIL " ++ name))

private def file (dir base path : String) : IO OriginalFile :=
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ base)⟩

private def site (e : OriginalFile) : OriginalOccurrence :=
  ⟨e.path,((String.fromUTF8? e.bytes).getD "").splitOn "\n\n" |>.length⟩

private def originalText (files : List OriginalFile) (n : NameWindow) : Option String := do
  let f ← files.find? (·.path == n.site.path)
  String.fromUTF8? (f.bytes.extract n.site.lo n.site.hi)

private def selectedLeft : Option Pilot648 → Bool
  | some (.role _ _ t) => (t.selected.map (·.path)) == some "left.yu"
  | _ => false

private def sameClean (name : String) (base plus : List OriginalFile) (q : OriginalOccurrence) : IO Unit := do
  let some old := runPilot648 base q | throw (IO.userError (name ++ " old clean"))
  expect (name ++ ": old answer selects left.yu") (selectedLeft (some old))
  expect (name ++ ": no static error; exact old/new report and wire unchanged")
    (readMethodFaults plus q == some [] && runPilot650 plus q == some (.resolved old) &&
      checkPilot650 plus q (.resolved old))

private def checkCase (label : String) (files : List OriginalFile) (q : OriginalOccurrence)
    (kind : MethodFaultKind) (role method path : String) : IO MethodFault := do
  let some p := lexicalPack files q | throw (IO.userError (label ++ " lexical pack failed"))
  let some s := readLoadedMethods p | throw (IO.userError (label ++ " lexical rows failed"))
  expect (label ++ ": actual loaded roster includes role row")
    (s.impls.any (fun i => i.role.name == role && i.role.site.path == path))
  let o := runPilot650 files q
  let some (.staticRejected [d]) := o
    | throw (IO.userError (label ++ " did not produce exactly one static diagnosis: " ++ reprStr o))
  expect (label ++ ": exact method and original UTF-8 windows")
    (d.kind == kind && d.role.name == role && d.implementation.name == role &&
      d.method.name == method && d.implementation.site.path == path &&
      (kind != .unexpected || d.method.site.path == path) &&
      [d.role,d.implementation,d.signature,d.method].all
        (fun n => originalText files n == some n.name))
  expect (label ++ ": unmodified diagnostic accepted")
    (checkPilot650 files q (.staticRejected [d]))
  expect (label ++ ": name/file/window/cross-role/kind mutations rejected")
    (![ {d with method := {d.method with name := "forged"}},
         {d with implementation := {d.implementation with site := {d.implementation.site with path := "ghost.yu"}}},
         {d with implementation := {d.implementation with site := {d.implementation.site with row := d.implementation.site.row + 1}}},
         {d with method := {d.method with site := {d.method.site with lo := d.method.site.lo + 1}}},
         {d with method := {d.method with site := {d.method.site with hi := d.method.site.hi + 1}}},
         {d with role := d.implementation},
         {d with kind := if kind == .missing then .unexpected else .missing} ].any
      (fun changed => checkPilot650 files q (.staticRejected [changed])))
  expect (label ++ ": empty and duplicated reports rejected")
    (!checkPilot650 files q (.staticRejected []) && !checkPilot650 files q (.staticRejected [d,d]))
  return d

def main (args : List String) : IO Unit := do
  let d := args.headD "../notes/design/i133-c650/fixtures"
  let left ← file d "left.yu" "left.yu"
  let auditE ← file d "audit-entry.yu" "alpha.yu"
  let auditU ← file d "audit-unloaded.yu" "alpha.yu"
  let invalid ← file d "invalid-private-unary.yu" "release.yu"
  let auditBundle := [auditE,left,invalid]
  let q := site auditE
  let some old := runPilot648 auditBundle q | throw (IO.userError "old audit defect did not reproduce")
  expect "independent audit bundle: old C649 run selected left.yu and accepted report"
    (selectedLeft (some old) && checkPilot648 auditBundle q old)
  let actual ← checkCase "audit unchanged private unary" auditBundle q .unexpected "Cool" "warm" "release.yu"
  let withTwin := auditBundle ++ [{invalid with path := "backup.yu"}]
  let forged : MethodFault := {actual with
    implementation := {actual.implementation with site := {actual.implementation.site with path := "backup.yu"}},
    method := {actual.method with site := {actual.method.site with path := "backup.yu"}}}
  expect "same bytes at an unloaded twin path do not authenticate a substituted diagnosis"
    (originalText withTwin forged.method == some "warm" &&
      originalText withTwin forged.implementation == some "Cool" &&
      checkPilot650 withTwin q (.staticRejected [actual]) &&
      !checkPilot650 withTwin q (.staticRejected [forged]))
  expect "old positive report cannot bypass new diagnostic"
    (!checkPilot650 auditBundle q (.resolved old))
  sameClean "same invalid unary bytes unloaded" [auditU,left] [auditU,left,invalid] (site auditU)
  let malformed : OriginalFile := ⟨"release.yu", ByteArray.mk #[255, 254, 192, 10]⟩
  sameClean "unloaded invalid UTF-8 never parsed" [auditU,left] [auditU,left,malformed] (site auditU)
  let fixedText := ((String.fromUTF8? invalid.bytes).getD "").replace ".warm " ".cool "
  let restored := [auditE,left,{invalid with bytes := fixedText.toUTF8}]
  sameClean "audit repair keeps actual call" restored restored q

  for arity in ["unary","binary"] do
    let unary := arity == "unary"
    let e ← file d (if unary then "unary-entry.yu" else "audit-entry.yu") "alpha.yu"
    let u ← file d (if unary then "unary-unloaded.yu" else "audit-unloaded.yu") "alpha.yu"
    let role := if unary then "Check" else "Examine"
    let meth := if unary then "check" else "scan"
    for vis in ["my","pub"] do
      let label := arity ++ "-" ++ vis
      let f ← file d (label ++ "-extra.yu") "release.yu"
      let missing ← file d (label ++ "-missing.yu") "release.yu"
      let right ← file d (label ++ "-right.yu") "release.yu"
      let _ ← checkCase (label ++ " extra loaded (unused)") [e,left,f] (site e)
        .unexpected role "other" "release.yu"
      let _ ← checkCase (label ++ " missing loaded") [e,left,missing] (site e)
        .missing role meth "release.yu"
      sameClean (label ++ " extra unloaded") [u,left] [u,left,f] (site u)
      sameClean (label ++ " correct loaded") [e,left,right] [e,left,right] (site e)
  let he ← file d "unary-entry.yu" "alpha.yu"
  let helper ← file d "unary-my-helper-only.yu" "release.yu"
  let _ ← checkCase "helper with name check is not an implementing method" [he,left,helper] (site he)
    .missing "Check" "check" "release.yu"
  let top ← file d "entry-private-extra.yu" "alpha.yu"
  let _ ← checkCase "entry-level unary extra" [top,left] (site top) .unexpected "Check" "other" "alpha.yu"

  let m ← file d "unary-my-missing.yu" "release.yu"
  let x ← file d "unary-pub-extra.yu" "spare.yu"
  let e ← file d "unary-entry.yu" "alpha.yu"
  let two := {e with bytes := "mod spare;\n\n".toUTF8 ++ e.bytes}
  let both := [two,left,m,x]
  let some (.staticRejected [a,b]) := runPilot650 both (site two)
    | throw (IO.userError "two loaded errors")
  expect "deterministic packet preserves order, both faults and both file origins"
    (a.kind == .unexpected && a.implementation.site.path == "spare.yu" &&
      b.kind == .missing && b.implementation.site.path == "release.yu" &&
      checkPilot650 both (site two) (.staticRejected [a,b]) &&
      !checkPilot650 both (site two) (.staticRejected [b,a]) &&
      !checkPilot650 both (site two) (.staticRejected [a]) &&
      runPilot650 (both.reverse) (site two) == some (.staticRejected [a,b]))

  let wrongOnly : OriginalFile := ⟨"release.yu",
    "my impl Check acorn:\n    our x.other u = \"片側\"\n".toUTF8⟩
  let oneRow := [e,left,wrongOnly]
  let some (.staticRejected [miss,extra]) := runPilot650 oneRow (site e)
    | throw (IO.userError "two faults from one impl")
  expect "a wrong-only method triggers both kinds on the same declaration"
    (miss.kind == .missing && extra.kind == .unexpected &&
      miss.implementation == extra.implementation && miss.method.name == "check" &&
      extra.method.name == "other" && checkPilot650 oneRow (site e) (.staticRejected [miss,extra]))

  let field := (((String.fromUTF8? auditE.bytes).getD "")).replace
    "({box: coil released}).scan (amber::glow)" "({scan: \\z -> \"上の段\"}).scan (coil released)"
  let fieldE := {auditE with bytes := field.toUTF8}
  let fieldFiles := [fieldE,left,invalid]
  let _ ← checkCase "loaded static error before upper field" fieldFiles (site fieldE) .unexpected
    "Cool" "warm" "release.yu"
  pure ()
