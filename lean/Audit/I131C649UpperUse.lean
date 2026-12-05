import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

private def require649 (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ label) else throw (IO.userError ("FAIL " ++ label))

private def testUpperUse649 (dir label prefixText suffixText : String) : IO Unit := do
  let raw ← IO.FS.readFile (dir ++ "/entry-upper-field.yu")
  let loaded ← IO.FS.readBinFile (dir ++ "/looping.yu")
  let [pre,post] := raw.splitOn ".view (loop prepared)" |
    throw (IO.userError "unexpected authored terminal call")
  let lead := pre ++ ".view (" ++ prefixText
  let text := lead ++ "prepared" ++ suffixText ++ ")" ++ post
  let b : OriginalFile := ⟨"entry.yu",text.toUTF8⟩
  let fs := [b,⟨"looping.yu",loaded⟩]
  let q : OriginalOccurrence := ⟨"entry.yu",17⟩
  let some (.upper r w tr) := runPilot648 fs q | throw (IO.userError ("upper use failed: " ++ label))
  let some useSite := tr.useSite | throw (IO.userError "successful upper route has no original use")
  let lo := lead.utf8ByteSize
  require649 ("upper binding " ++ label)
    (checkPilot648 fs q (.upper r w tr) && tr.members.length == 1 && tr.retained.length == 4 &&
      useSite.path == b.path && useSite.lo == lo && useSite.hi == lo+8 &&
      String.fromUTF8? (b.bytes.extract useSite.lo useSite.hi) == some "prepared")
  let wrong : FileSite := {useSite with lo := lo-1, hi := lo+7}
  require649 ("one-byte left shift rejects: " ++ label)
    (!checkPilot648 fs q (.upper r w {tr with useSite := some wrong}))

def main (args : List String) : IO Unit := do
  let dir := args.headD "../notes/design/i131-c648/fixtures"
  testUpperUse649 dir "direct" "loop " ""
  testUpperUse649 dir "listed" "[loop " "]"
  testUpperUse649 dir "record" "{n: loop " "}"
