import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Where653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def bodyEdit (f : OriginalFile) (clause : String) : OriginalFile :=
  let txt := (String.fromUTF8? f.bytes).getD ""
  {f with bytes := (txt.replace "\n    our x.view" ("\n" ++ clause ++ "\n    our x.view")).toUTF8}

private def readOnlyBlock (f : OriginalFile) : Option (HeadRead × List WhereAt) := do
  let [b] ← readOriginalBlocks f | none
  readOriginalWhere f b

def main (args : List String) : IO Unit := do
  let raw ← IO.FS.readBinFile (args.head! ++ "/rowgood.yu")
  let base : OriginalFile := ⟨"rowgood.yu",raw⟩
  let actual := bodyEdit base "    where Bound('a)"
  let some (h,ws) := readOnlyBlock actual | throw (IO.userError "where original bytes")
  let actualShape : Shape := .record "n" (.cycle 11)
  require "ordinary where input carries its original full UTF-8 slice"
    (ws.length == 1 && ws.all (fun s =>
      s.span.path == "rowgood.yu" && s.span.lo < s.span.hi &&
      actual.bytes.extract s.span.lo s.span.hi == "    where Bound('a)".toUTF8))
  require "authored eligible where input forces K2 before a keeper"
    (plainElection actualShape [h] == .kept h &&
      seenWhereCycle h actualShape ws && whereElection actualShape [(h,ws)] == .rejectedK2)
  require "where K2 overrides otherwise ambiguous order in both directions"
    (whereElection actualShape [(h,ws),(h,[])] == .rejectedK2 &&
      whereElection actualShape [(h,[]),(h,ws)] == .rejectedK2)
  require "where input may not capture a row binder as a value"
    ((readOnlyBlock (bodyEdit base "    where Bound('effect)")).isNone)
  let different := bodyEdit base "    where Bound(seed, out = 'a)"
  let some (u,news) := readOnlyBlock different | throw (IO.userError "named output decode")
  require "using a capture as named output alone does not inspect any input cycle"
    (u == h && !seenWhereCycle u actualShape news &&
      whereElection actualShape [(u,news)] == .kept u)
  require "a mismatching ordinary position contributes neither keeper nor where K2"
    (whereElection (.record "m" (.cycle 11)) [(h,ws)] == .noMatch)
