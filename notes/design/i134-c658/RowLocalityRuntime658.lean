import PacketChecks658

open C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "fixtures/producer-entry.yu"
private def child := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def source (s : String) : List OriginalFile :=
  [⟨"e.yu",s.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
private def row (files : List OriginalFile) : Option BoundRow655 := do
  let f ← readFrontier655 files q
  let st ← readUpperStatic655 files f.entry q
  readBoundRow655 f.entry st.terminal
private def assertCheck (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let effect := source raw
  let pureInput := source (raw.replace "my f () = E::o()" "my f () = true")
  let some erow := row effect | throw (IO.userError "no effect row")
  let some prow := row pureInput | throw (IO.userError "no pure row")
  let some e := runReport effect q | throw (IO.userError "no effect report")
  let some p := runReport pureInput q | throw (IO.userError "no pure report")
  let some x := e.retained | throw (IO.userError "no effect producer")
  let some y := p.retained | throw (IO.userError "no pure producer")
  assertCheck "an actual pure callback changes the row from E::o to pure without using annotation as evidence"
    (erow.body == .operation "E" "o" && erow.operationAt.isSome &&
      prow.body == .pure && prow.operationAt.isNone)
  assertCheck "effect versus pure does not choose a different fallback head or earlier release solve"
    (e.result == p.result && x.producer.release == y.producer.release &&
      x.windows == y.windows && x.projection == y.projection)
  assertCheck "the changed callback shifts both following anchors by two bytes, so reports cannot be exchanged"
    (x.anchors.recursive.lo == y.anchors.recursive.lo + 2 &&
      x.anchors.release.lo == y.anchors.release.lo + 2 &&
      checkReport pureInput q p && !checkReport pureInput q e && !checkReport effect q p)
