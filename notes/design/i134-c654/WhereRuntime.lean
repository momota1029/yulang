import Yulang.GeneralDeclarativeI65I74SurfaceA2I134WhereInput654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def edit (f : OriginalFile) (a b : String) : OriginalFile :=
  {f with bytes := (((String.fromUTF8? f.bytes).getD "").replace a b).toUTF8}

private def occ (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,(((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

private def elected (r : Option ScopeResult654) (c : ScopedTypedWhere654 → Bool) : Bool :=
  match r with
  | some (.elected p) => c p
  | _ => false

private def isKeeper (e : OriginalElection) : Bool :=
  match e with | .kept _ => true | _ => false

def main (args : List String) : IO Unit := do
  let before := args[0]!
  let here := args[1]!
  let rd (dir name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let entry ← rd before "entry" "entry.yu"
  let hit ← rd here "where-hit" "rowgood.yu"
  let nonOut ← rd here "where-no-output" "rowgood.yu"
  let k2 ← rd here "where-k2" "rowgood.yu"
  let q := occ entry
  let got := runScopedWhere [entry,hit] q
  let some (.elected kept) := got | throw (IO.userError "original where ground")
  require "real typed release plus original where scope elects the authored row"
    (isKeeper kept.decision && kept.inputs.rows.length == 1 &&
      kept.prelude.release.left.body.text == "明示左")
  require "where source windows are exact bytes in the original visible child"
    (kept.inputs.rows.any (fun h => h.clauses.any (fun w =>
      w.span.path == hit.path &&
      hit.bytes.extract w.span.lo w.span.hi == "    where LeftLabel(seed, out = rose)".toUTF8)))
  require "changing a related output does not filter the keeper"
    (elected (runScopedWhere [entry,nonOut] q) (fun s => s.decision == kept.decision))
  require "where on captured ordinary cycle takes K2 before an otherwise valid keeper"
    (elected (runScopedWhere [entry,k2] q) (fun s => s.decision == .rejectedK2))
  let hidden := edit k2 "our impl" "my impl"
  require "hidden K2 still has a loaded where receipt but cannot supply visible K2"
    (elected (runScopedWhere [entry,hidden] q) (fun s => s.decision == .noMatch &&
      s.inputs.rows.length == 1 && s.inputs.visible.isEmpty))
  let bad := edit hidden "our x.view" "our x.other"
  let noRelease := edit entry "my prepared = [seed::one].make_ready ()" "my prepared = true"
  require "original static faults take priority over malformed release and unavailable outcome"
    (match runScopedWhere [noRelease,bad] (occ noRelease) with
     | some (.staticRejected st) => st.faults.length == 2
     | _ => false)
  let notPart := edit hit "LeftLabel(seed, out = rose)" "LeftLabel('effect, out = rose)"
  require "capturing a row binder as an ordinary where input is out of scope"
    ((runScopedWhere [entry,notPart] q).isNone)
  let rightHit ← rd here "where-hit" "rowsecond.yu"
  let rightK2 ← rd here "where-k2" "rowsecond.yu"
  let two ← rd before "entry-both" "entry.yu"
  let rev ← rd before "entry-both-reversed" "entry.yu"
  let bothOK := [two,rev].all (fun e =>
    elected (runScopedWhere [e,hit,rightHit] (occ e)) (fun s => s.decision == .ambiguous) &&
    elected (runScopedWhere [e,hit,rightK2] (occ e)) (fun s => s.decision == .rejectedK2))
  require "two original child orders preserve ambiguity and where K2 priority" bothOK
  let outside := edit hit "(relay 'effect)" "'value"
  require "ordinary second binder is not silently dropped from the admitted roster"
    ((runScopedWhere [entry,outside] q).isNone)
