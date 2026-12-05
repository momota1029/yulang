import PacketChecks658

open C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

private def raw := include_str "fixtures/producer-entry.yu"
private def child := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def files (body : String) (childPath : String) (implBody : String) : List OriginalFile :=
  [⟨"e.yu",body.toUTF8⟩,⟨childPath,implBody.toUTF8⟩]
private def require (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let original := files raw "h.yu" child
  let some kept := runReport original q | throw (IO.userError "no original")
  let some _ := kept.retained | throw (IO.userError "no original producer")
  let moved := files (raw.replace "mod h;" "mod j;") "j.yu" child
  let some rerooted := runReport moved q | throw (IO.userError "no moved report")
  require "identical child bytes at a fresh imported path preserve the earlier entry producer but not the child-origin result"
    (rerooted.retained == kept.retained && rerooted.result != kept.result &&
      checkReport moved q rerooted && !checkReport moved q kept && !checkReport original q rerooted)
  let modified := files raw "h.yu" (child.replace "\"\"" "\"!\"")
  let some changed := runReport modified q | throw (IO.userError "no result with changed literal")
  require "same child path with changed method literal cannot borrow the old result or alter the earlier producer"
    (changed.retained == kept.retained && changed.result != kept.result &&
      checkReport modified q changed && !checkReport modified q kept)
  let unused := original ++ [⟨"j.yu",child.toUTF8⟩]
  require "the same child text in an unimported file cannot replace the original child"
    (checkReport unused q kept && !checkReport unused q rerooted)
  require "the correct ordinal in another source path is not the original entry occurrence"
    (!checkReport original ⟨"h.yu",15⟩ kept)
