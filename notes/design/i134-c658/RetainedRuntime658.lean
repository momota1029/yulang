import FallbackWithProducer658
import FallbackObserved

open C658 C657Fallback
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def entryText := include_str "fixtures/producer-entry.yu"
private def childText := include_str "fixtures/producer-child.yu"
private def callSite : OriginalOccurrence := ⟨"e.yu",15⟩
private def bundle (text child : String) : List OriginalFile :=
  [⟨"e.yu",text.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
private def sees (text : String) (s : FileSite) (want : String) : Bool :=
  s.path == "e.yu" && text.toUTF8.extract s.lo s.hi == want.toUTF8
private def require (name : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ name) else throw (IO.userError name)
private def hasFallback (x : Report658) : Bool :=
  match x.result with | .literalFallback (.kept _) (some _) => true | _ => false

def main : IO Unit := do
  let bytes := bundle entryText childText
  let some x := runReport bytes callSite | throw (IO.userError "no retention report")
  let some p := x.retained | throw (IO.userError "no earlier producer")
  require "fallback keeper, checked literal body, completed earlier release and three original windows"
    (hasFallback x && p.producer.release.base.complete &&
     sees entryText p.anchors.recursive "my j(k: e) = {n: j k}" &&
     sees entryText p.anchors.release "my a = [e::t].p ()" &&
     sees entryText p.projection.rhs "list 'a::a")
  require "four earlier type/body windows sit in the authored entry"
    (sees entryText p.windows.left.typeAt "e" && sees entryText p.windows.left.bodyAt "\"\"" &&
     sees entryText p.windows.right.typeAt "e" && sees entryText p.windows.right.bodyAt "\"\"")
  let alt := entryText.replace "list 'a::a" "list 'a::b"
  let some y := runReport (bundle alt childText) callSite | throw (IO.userError "no alternate")
  let some p' := y.retained | throw (IO.userError "no alternate producer")
  require "same-width projection moves to the actual other authored child without changing the role"
    (y.result == x.result && p'.producer.projection.member == "b" &&
     p'.producer.release.projection.any (fun z => z.whereRole == "R" && z.whereOrdinal == 1) &&
     p'.projection.rhs == p.projection.rhs && sees alt p'.projection.rhs "list 'a::b" &&
     !(sees alt p.projection.rhs "list 'a::a"))
  let absent := entryText.replace "list 'a::a" "list 'a::z"
  require "missing projection removes producer evidence but keeps the independent role result"
    ((runReport (bundle absent childText) callSite).any (fun z => z.result == x.result && z.retained.isNone))
  let annotation := entryText.replace "my j(k: e)" "my j(k: z)"
  require "wrong recursion annotation removes producer evidence but not the fallback"
    ((runReport (bundle annotation childText) callSite).any (fun z => z.result == x.result && z.retained.isNone))
  let hidden := childText.replace "our impl" "my impl"
  require "non-selected hidden role still retains the genuine earlier producer"
    ((runReport (bundle entryText hidden) callSite).any (fun z =>
      match z.result with
      | .literalFallback .noMatch none => z.retained == some p
      | _ => false))
  require "pointing at the real release line is not a valid consumer occurrence"
    ((runReport bytes ⟨"e.yu",14⟩).isNone)
  require "earlier compact example without producer returns the same fallback, not a fake witness"
    ((runReport C657Fallback.files C657Fallback.q).any (fun z => hasFallback z && z.retained.isNone))
  let upper := entryText.replace "{w:" "{v:"
  require "restoring the requested field preserves the previous upper result, adding nothing"
    ((runReport (bundle upper childText) callSite).any (fun z =>
      match z.result with | .previous _ => z.retained.isNone | _ => false))
