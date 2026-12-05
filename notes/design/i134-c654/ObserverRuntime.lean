import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Observer654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def textOf (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def edit (f : OriginalFile) (a b : String) : OriginalFile :=
  {f with bytes := ((textOf f).replace a b).toUTF8}
private def q (f : OriginalFile) : OriginalOccurrence := ⟨f.path,((textOf f).splitOn "\n\n").length⟩

private def hasOriginal {o : OriginalObservation654} (fs : List OriginalFile) (e : OriginalFile) :
    Bool := checkObservation fs (q e) o && some o.result == runOriginalResult fs (q e)

private def showWindow (f : OriginalFile) (s : FileSite) (t : String) : Bool :=
  s.path == f.path && f.bytes.extract s.lo s.hi == t.toUTF8

def main (args : List String) : IO Unit := do
  let rd (dir name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let (old,dir) := (args[0]!,args[1]!)
  let e ← rd old "entry" "entry.yu"
  let hit ← rd dir "where-hit" "rowgood.yu"
  let miss ← rd dir "where-no-output" "rowgood.yu"
  let k ← rd dir "where-k2" "rowgood.yu"
  let fs := [e,hit]
  let some o := observeOriginal fs (q e) | throw (IO.userError "observation")
  let .elected p := o.result.judgment | throw (IO.userError "typed")
  let some (.string dict) := o.result.ready | throw (IO.userError "dictionary")
  let some tokens := o.release | throw (IO.userError "release")
  let h := dict.selected.head
  let a := p.inputs.source.argument
  require "typed original result erases unchanged and has its independent release witnesses"
    (hasOriginal (o := o) fs e && showWindow e tokens.right.bodyAt "\"既定右\"")
  require "actual effect, nominal declaration, field row, and child binder use their own slices"
    (a.body.lower == ["flip"] && showWindow e a.callbackSite "flip::coin()" &&
      showWindow e a.declarationSite "'e" && showWindow e a.fieldRowSite "'e" &&
      a.declarationSite != a.fieldRowSite && showWindow hit h.binderSite "'effect" &&
      a.argumentSite.path == e.path && h.headerSite.path == hit.path)
  require "one-way row and two-way head-binder identities are distinct"
    (dict.rowEdges.contains (.argument a.argumentSite,.head h.headerSite) &&
      !dict.rowEdges.contains (.head h.headerSite,.argument a.argumentSite) &&
      dict.rowEdges.contains (.head h.headerSite,.binder h.binderSite) &&
      dict.rowEdges.contains (.binder h.binderSite,.head h.headerSite))
  let wrongBody := {tokens.right.bodyAt with hi := tokens.right.bodyAt.hi - 1}
  let wrongRight := {tokens.right with bodyAt := wrongBody}
  let wrongRelease := {tokens with right := wrongRight}
  require "producer whitespace/codepoint confusion cannot shift a UTF-8 token"
    (!checkObservation fs (q e) {o with release := some wrongRelease})
  require "typed observations do not accept omitted or swapped release data"
    (!checkObservation fs (q e) {o with release := none} &&
      !checkObservation fs (q e) {o with release := some ⟨tokens.right,tokens.left⟩})
  let some noneDict := observeOriginal [e,miss] (q e) | throw (IO.userError "deferred dictionary")
  require "missing bounded associated output changes the dictionary, not election or release"
    (hasOriginal (o := noneDict) [e,miss] e && noneDict.result.ready.isNone && noneDict.release == o.release &&
      (match noneDict.result.judgment with | .elected other => other.decision == p.decision | _ => false))
  let some k2 := observeOriginal [e,k] (q e) | throw (IO.userError "K2 observation")
  require "K2 retains its old verdict and independent producer, without a dictionary"
    (hasOriginal (o := k2) [e,k] e && k2.release == o.release && k2.result.ready.isNone &&
      (match k2.result.judgment with | .elected other => other.decision == .rejectedK2 | _ => false))
  let hidden := edit hit "our impl" "my impl"
  let some absent := observeOriginal [e,hidden] (q e) | throw (IO.userError "hidden observation")
  require "private row endpoint remains loaded with no visible match"
    (hasOriginal (o := absent) [e,hidden] e && absent.release == o.release &&
      (match absent.result.judgment with
        | .elected other =>
          other.decision == .noMatch && other.inputs.source.loaded.length == 1 && other.inputs.visible.isEmpty &&
            (other.inputs.source.loaded.all fun j => (rosterFlows other.inputs.source).contains
              (.argument other.inputs.source.argument.argumentSite,.head j.headerSite))
        | _ => false))
  let two ← rd old "entry-both" "entry.yu"
  let rev ← rd old "entry-both-reversed" "entry.yu"
  let twin ← rd dir "where-hit" "rowsecond.yu"
  require "two original child orders keep both physical rows and ambiguity"
    ([two,rev].all fun x =>
      match observeOriginal [x,hit,twin] (q x) with
      | some r =>
        hasOriginal (o := r) [x,hit,twin] x && r.release.isSome && r.result.ready.isNone &&
          (match r.result.judgment with
          | .elected j => j.decision == .ambiguous && j.inputs.source.loaded.length == 2
          | _ => false)
      | none => false)
  let s ← rd dir "static-small-entry" "entry.yu"
  let bad ← rd dir "static-small-child" "h.yu"
  let some rejected := observeOriginal [s,bad] (q s) | throw (IO.userError "static diagnostic")
  require "genuine private static fault has no producer or dictionary premise"
    (hasOriginal (o := rejected) [s,bad] s &&
      rejected.release.isNone && rejected.result.ready.isNone &&
      (match rejected.result.judgment with | .staticRejected m => m.faults.length == 2 | _ => false))
  require "a static diagnostic cannot take somebody else's producer readback"
    (!checkObservation [s,bad] (q s) {rejected with release := o.release})
