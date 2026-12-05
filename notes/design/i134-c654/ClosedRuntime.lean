import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Noninterference654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def textOf (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence := ⟨f.path,((textOf f).splitOn "\n\n").length⟩
private def snip (f : OriginalFile) (s : FileSite) : ByteArray := f.bytes.extract s.lo s.hi

private def scopeAndWhere (f h : OriginalFile) : Option (ScopedTypedWhere654 × WhereAt) := do
  let .elected s ← runScopedWhere [f,h] (q f) | none
  let [r] := s.inputs.rows | none
  let [w] := r.clauses | none
  return (s,w)

def main (args : List String) : IO Unit := do
  let rd (dir name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let (old,dir) := (args[0]!,args[1]!)
  let e ← rd old "entry" "entry.yu"
  let hit ← rd dir "where-hit" "rowgood.yu"
  let noOut ← rd dir "where-no-output" "rowgood.yu"
  let k2 ← rd dir "where-k2" "rowgood.yu"
  let some (s,w) := scopeAndWhere e hit | throw (IO.userError "matching closed where")
  let some (t,v) := scopeAndWhere e noOut | throw (IO.userError "different named result")
  let some pass := inspectClosedWhere [e,hit] s.prelude w | throw (IO.userError "closed positive")
  let some differ := inspectClosedWhere [e,noOut] t.prelude v | throw (IO.userError "closed mismatch")
  require "closed authored child is readable before comparing its nominal output"
    (pass.child.ty.nominal == "rose" && pass.request.expect == "rose" &&
      (readGroundWhereLeaf [e,hit] s.prelude w).isSome &&
      snip e pass.tokens.bodyAt == "\"明示左\"".toUTF8)
  require "mismatch can have the same actual child and all its UTF-8 windows"
    (s.decision == t.decision && s.inputs.visible.map electionInputs654 == t.inputs.visible.map electionInputs654 && pass.child == differ.child && pass.tokens == differ.tokens &&
      differ.child.ty.nominal == "rose" && differ.request.expect == "azure" &&
      (readGroundWhereLeaf [e,noOut] t.prelude v).isNone)
  let forged := {v with span := {v.span with path := "copy.yu"}}
  require "same logical condition without its original byte source is not an inspection"
    ((inspectClosedWhere [e,noOut] t.prelude forged).isNone)
  let some (bad,k) := scopeAndWhere e k2 | throw (IO.userError "K2 case")
  require "K2 is not misreported as closed nominal disagreement"
    (bad.decision == .rejectedK2 && (inspectClosedWhere [e,k2] bad.prelude k).isNone)
