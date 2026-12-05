import Yulang.GeneralDeclarativeI65I74SurfaceA2I134RetainedStaging656

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def originalText : String := include_str "fixtures/retained-field.yu"
private def original : OriginalFile := ⟨"a.yu",originalText.toUTF8⟩
private def atCall : OriginalOccurrence := ⟨"a.yu",13⟩

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def atBytes (s : FileSite) (expected : String) : Bool :=
  s.path == original.path && original.bytes.extract s.lo s.hi == expected.toUTF8

def main : IO Unit := do
  let raw := [original]
  let some final := runFinalView655 raw atCall | throw (IO.userError "no final result")
  let some p := retainedUpperOf655 final | throw (IO.userError "no retained producer")
  let some pair := readProducerAnchors655 raw atCall p | throw (IO.userError "no producer anchors")
  let some w := readProjectionWindow655 raw p | throw (IO.userError "no projection anchor")
  require "original upper keeps the completed release and exact three source windows"
    (p.release.base.complete && p.projection.owner == p.release.base.root &&
      checkFinalProducerAnchors655 raw atCall final pair && checkFinalProjection655 raw atCall final w &&
      atBytes pair.recursive "my j(k: e) = {n: j k}" && atBytes pair.release "my a = [e::t].p ()" &&
      atBytes w.rhs "list 'a::a")
  require "same bytes at the release line do not authorize a terminal consumer occurrence"
    ((runFinalView655 raw ⟨"a.yu",12⟩).isNone &&
      !checkFinalProducerAnchors655 raw ⟨"a.yu",12⟩ final pair)
  let other := {original with bytes := ((originalText.replace "list 'a::a" "list 'a::b")).toUTF8}
  let some v₂ := runFinalView655 [other] atCall | throw (IO.userError "alternate projection")
  let some p₂ := retainedUpperOf655 v₂ | throw (IO.userError "alternate producer")
  let some w₂ := readProjectionWindow655 [other] p₂ | throw (IO.userError "alternate anchor")
  require "a same-width RHS change selects the other authored child, not the old projection"
    (p₂.projection.member == "b" &&
      (p₂.release.projection.any fun pr => pr.whereRole == "R" && pr.whereOrdinal == 1) &&
      w.rhs == w₂.rhs && checkFinalProjection655 [other] atCall v₂ w₂ &&
      !checkFinalProjection655 [other] atCall v₂ w)
  let missing := {original with bytes := ((originalText.replace "list 'a::a" "list 'a::z")).toUTF8}
  require "a callback cannot repair a projection to a missing associated output"
    ((runFinalView655 [missing] atCall).isNone &&
      !checkFinalProjection655 [missing] atCall final w)
  let badAnn := {original with bytes := ((originalText.replace "my j(k: e)" "my j(k: f)")).toUTF8}
  require "original producer annotation is required when the consumer bytes have not changed"
    ((runFinalView655 [badAnn] atCall).isNone &&
      !checkFinalProducerAnchors655 [badAnn] atCall final pair)
