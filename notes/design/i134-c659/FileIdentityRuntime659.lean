import Relocation659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

private def raw := include_str "../i134-c656/fixtures/ordinary-kept.yu"
private def child := include_str "../i134-c656/fixtures/ingress-public.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def originals (s : String) : List OriginalFile :=
  [⟨"e.yu",s.toUTF8⟩,⟨"h.yu",child.toUTF8⟩,⟨"z.yu",child.toUTF8⟩]
private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let inH := originals raw
  let inZ := originals (raw.replace "mod h;" "mod z;")
  let some h := runGraph inH q | throw (IO.userError "original h module unreadable")
  let some z := runGraph inZ q | throw (IO.userError "original z module unreadable")
  let [hr] := h.receipts | throw (IO.userError "unloaded z clone leaked into h roster")
  let [zr] := z.receipts | throw (IO.userError "unloaded h clone leaked into z roster")
  require "equal spelling and byte offsets in different files do not authenticate a borrowed header or binder"
    (hr.head.head == zr.head.head &&
      hr.head.headerSite.path == "h.yu" && zr.head.headerSite.path == "z.yu" &&
      hr.head.headerSite.lo == zr.head.headerSite.lo && hr.head.headerSite.hi == zr.head.headerSite.hi &&
      hr.head.binderSite.lo == zr.head.binderSite.lo && hr.head.binderSite.hi == zr.head.binderSite.hi &&
      checkGraph inH q h && checkGraph inZ q z && !checkGraph inH q z && !checkGraph inZ q h)
  let spliced := {hr with head := {hr.head with binderSite := zr.head.binderSite}}
  require "a valid header cannot carry a same-spelled binder borrowed from an unloaded original file"
    (!checkGraph inH q {h with receipts := [spliced]})
