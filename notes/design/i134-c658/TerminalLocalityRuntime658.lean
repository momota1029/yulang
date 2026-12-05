import PacketChecks658

open C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "fixtures/producer-entry.yu"
private def child := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def source (s : String) : List OriginalFile :=
  [⟨"e.yu",s.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
private def require (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let initial := source raw
  let renamed := source (raw.replace "my b = ({w:" "my c = ({w:")
  let some old := runReport initial q | throw (IO.userError "no old")
  let some fresh := runReport renamed q | throw (IO.userError "no renamed")
  let some x := old.retained | throw (IO.userError "no old producer")
  let some y := fresh.retained | throw (IO.userError "no renamed producer")
  require "changing the same-width terminal binding changes the legacy carrier placeholder, not the earlier solve"
    (x.producer.source.consumer != y.producer.source.consumer &&
      x.producer.lexical == y.producer.lexical &&
      x.producer.source.decls == y.producer.source.decls &&
      x.producer.source.recursion == y.producer.source.recursion &&
      x.producer.source.producer == y.producer.source.producer &&
      x.producer.projection == y.producer.projection && x.producer.release == y.producer.release)
  require "the seven original earlier windows and role result are unchanged"
    (x.anchors == y.anchors && x.windows == y.windows && x.projection == y.projection &&
      old.result == fresh.result)
  require "complete reports still authenticate the exact terminal source when checking the full packet"
    (checkReport renamed q fresh && !checkReport renamed q old && !checkReport initial q fresh)
