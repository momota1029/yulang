import PacketChecks658

open C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "fixtures/producer-entry.yu"
private def child := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def files (s : String) : List OriginalFile :=
  [⟨"e.yu",s.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
private def require (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let some kept := runReport (files raw) q | throw (IO.userError "no original")
  let some evidence := kept.retained | throw (IO.userError "no original producer")
  let bare := {kept with retained := none}
  require "exact report accepted and omission of the actual producer rejected"
    (checkReport (files raw) q kept && !checkReport (files raw) q bare)
  let altered := raw.replace "list 'a::a" "list 'a::b"
  let some alt := runReport (files altered) q | throw (IO.userError "no alternate")
  require "alternate original accepts its own report and rejects the old one despite same role"
    (alt.result == kept.result && checkReport (files altered) q alt &&
      !checkReport (files altered) q kept && !checkReport (files raw) q alt)
  let removed := raw.replace "list 'a::a" "list 'a::z"
  require "absent projection admits unchanged fallback without evidence, not borrowed evidence"
    (checkReport (files removed) q bare && !checkReport (files removed) q kept)
  let relabel := {evidence with anchors := {evidence.anchors with release := evidence.anchors.recursive}}
  require "recursion window cannot replace the actual release window"
    (!checkReport (files raw) q {kept with retained := some relabel})
  let wrong := {evidence with projection := {evidence.projection with rhs := evidence.anchors.release}}
  require "actual release line cannot replace the projection source window"
    (!checkReport (files raw) q {kept with retained := some wrong})
  let swapped := {evidence with windows := ⟨evidence.windows.right,evidence.windows.left⟩}
  require "the two child-origin packets cannot be exchanged even with equal printed types and bodies"
    (!checkReport (files raw) q {kept with retained := some swapped})
  require "the same completed report cannot be submitted at the earlier release position"
    (!checkReport (files raw) ⟨"e.yu",14⟩ kept)
