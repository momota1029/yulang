import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Typed653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def edit (f : OriginalFile) (old new : String) : OriginalFile :=
  {f with bytes := (((String.fromUTF8? f.bytes).getD "").replace old new).toUTF8}

private def location (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,(((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

def main (args : List String) : IO Unit := do
  let src := args.head!
  let e : OriginalFile := ⟨"entry.yu",← IO.FS.readBinFile (src ++ "/entry.yu")⟩
  let h : OriginalFile := ⟨"rowgood.yu",← IO.FS.readBinFile (src ++ "/rowgood.yu")⟩
  let q := location e
  let some p := runPrelude [e,h] q | throw (IO.userError "real original producer/read")
  require "exact original prelude: no substituted row atom, role/enum/body bytes retained"
    (!((p.source.emit.splitOn "rowcarrierprojection").length > 1) &&
      p.lexical.all (fun d => d.original.origin.path == e.path &&
        e.bytes.extract d.original.origin.lo d.original.origin.hi == d.decl.emit.toUTF8))
  require "original producer and both genuine release leaves retain their existing source text"
    (p.source.producer.binding == "prepared" && p.source.recursion.annotation == "rose" &&
      p.release.left.body.text == "明示左" && p.release.right.body.text == "既定右" &&
      p.read.round == 1)
  let annotation := edit e "my loop(n: rose)" "my loop(n: azure)"
  require "wrong inherited release annotation is not hidden by a structurally valid plain election"
    ((runDirect [annotation,h] (location annotation)).isSome &&
      (runPrelude [annotation,h] (location annotation)).isNone)
  let unrecognized := edit e "enum azure = one" "enum azure = one\n\nstray future syntax"
  require "unexpected prelude blocks are not silently dropped"
    ((runPrelude [unrecognized,h] (location unrecognized)).isNone)
  let some typed := runTypedPlain [e,h] q | throw (IO.userError "typed plain original")
  require "pure original producer checked before using receiver with original plain verdict"
    (typed.prelude == p && typed.original.wire.any (fun w => w.method.body == "行・一") &&
      typed.producerRoot.original.text.startsWith "impl PairLabel" &&
      typed.leftHolder.original.text.startsWith "role LeftLabel" &&
      typed.rightHolder.original.text.startsWith "role RightLabel")
  require "true typed original scope rejects wrong annotation even if role name and raw head fit"
    ((runTypedPlain [annotation,h] (location annotation)).isNone)
  let privateHead := edit h "our impl" "my impl"
  require "typed plain private control preserves no-match without producing a dictionary"
    ((runTypedPlain [e,privateHead] q).any (fun r => r.original.scope.election == .noMatch &&
      r.original.wire.isNone && r.prelude.release.left.body.text == "明示左"))
  let two : OriginalFile := ⟨"entry.yu",← IO.FS.readBinFile (src ++ "/entry-both.yu")⟩
  let other : OriginalFile := ⟨"rowsecond.yu",← IO.FS.readBinFile (src ++ "/rowsecond.yu")⟩
  let cyclic : OriginalFile := ⟨"rowsecond.yu",← IO.FS.readBinFile (src ++ "/rowsecond-k2.yu")⟩
  require "typed plain ambiguity and K2 are independent of the same original producer release"
    ((runTypedPlain [two,h,other] (location two)).any (fun r => r.original.scope.election == .ambiguous &&
       r.original.wire.isNone && r.prelude.release == p.release) &&
      (runTypedPlain [two,h,cyclic] (location two)).any (fun r => r.original.scope.election == .rejectedK2 &&
       r.original.wire.isNone && r.prelude.release == p.release))
