import PacketChecks658

open C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "fixtures/producer-entry.yu"
private def child := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",16⟩
private def source (s : String) : List OriginalFile :=
  [⟨"e.yu",(raw.replace "mod h;" s).toUTF8⟩,⟨"h.yu",child.toUTF8⟩,⟨"i.yu",child.toUTF8⟩]
private def ambiguousOnly : C657Fallback.ExtendedFallback657 → Bool
  | .literalFallback .ambiguous none => true
  | _ => false
private def require (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let hi := source "mod h;\n\nmod i;"
  let ih := source "mod i;\n\nmod h;"
  let some a := runReport hi q | throw (IO.userError "missing h then i")
  let some b := runReport ih q | throw (IO.userError "missing i then h")
  let some ae := readEntry hi q.path | throw (IO.userError "no h/i entry")
  let some be := readEntry ih q.path | throw (IO.userError "no i/h entry")
  require "the loader really reverses the two original child paths and both reports are ambiguous"
    (ae.children.map (·.file.path) == ["h.yu","i.yu"] &&
      be.children.map (·.file.path) == ["i.yu","h.yu"] &&
      ambiguousOnly a.result && ambiguousOnly b.result)
  require "the real earlier producer still accompanies both non-selected outcomes"
    (a.retained.isSome && a.retained == b.retained)
  require "ambiguity has no winner or ordered roster field in the public packet, so the two canonical reports coincide"
    (a == b && checkReport hi q a && checkReport ih q b)
