import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ReleaseOrigins654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def textOf (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def edit (f : OriginalFile) (a b : String) : OriginalFile :=
  {f with bytes := ((textOf f).replace a b).toUTF8}

private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((textOf f).splitOn "\n\n").length⟩

private def slice (f : OriginalFile) (s : FileSite) (t : String) : Bool :=
  s.path == f.path && s.lo < s.hi && s.hi ≤ f.bytes.size &&
    f.bytes.extract s.lo s.hi == t.toUTF8

def main (args : List String) : IO Unit := do
  let rd (dir name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let (old,dir) := (args[0]!,args[1]!)
  let e ← rd old "entry" "entry.yu"
  let hit ← rd dir "where-hit" "rowgood.yu"
  let fs := [e,hit]
  let some p := runPrelude fs (q e) | throw (IO.userError "original producer")
  let some tokens := readReleaseTokens fs p | throw (IO.userError "four original windows")
  require "both type and UTF-8 body slices of the explicit left impl are original"
    (!p.release.left.ty.origin.isDefault && !p.release.left.body.origin.isDefault &&
     slice e tokens.left.typeAt "rose" && slice e tokens.left.bodyAt "\"明示左\"")
  require "both default tokens come from the original right role"
    (p.release.right.ty.origin.isDefault && p.release.right.body.origin.isDefault &&
     slice e tokens.right.typeAt "azure" && slice e tokens.right.bodyAt "\"既定右\"")
  let rightRole := "role RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\n"
  let late := edit (edit e rightRole "")
    "role Visit 'x 'y:" (rightRole ++ "role Visit 'x 'y:")
  let some lateP := runPrelude [late,hit] (q late) | throw (IO.userError "late role")
  let some lateTokens := readReleaseTokens [late,hit] lateP | throw (IO.userError "late tokens")
  require "late default follows original declaration position, not post-release placeholder"
    (lateTokens.right.typeAt.lo > lateTokens.left.typeAt.lo &&
     lateTokens.right.bodyAt.lo > lateTokens.left.bodyAt.lo &&
     slice late lateTokens.right.typeAt "azure" && slice late lateTokens.right.bodyAt "\"既定右\"")
  let overridden := edit e "impl RightLabel seed"
    "impl RightLabel seed:\n    type note = azure\n    our x.right_label u = \"上書右\""
  let some overrideP := runPrelude [overridden,hit] (q overridden) | throw (IO.userError "override")
  require "same name explicit override is not confused with the default type or body site"
    ((readReleaseTokens [overridden,hit] overrideP).any fun t =>
      !overrideP.release.right.ty.origin.isDefault && !overrideP.release.right.body.origin.isDefault &&
      slice overridden t.right.typeAt "azure" && slice overridden t.right.bodyAt "\"上書右\"")
  require "altering a single equal-width UTF-8 token invalidates an old release readback"
    ((readReleaseTokens [edit e "明示左" "偽造左",hit] p).isNone)
  require "duplicate original path invalidates old release readback"
    ((readReleaseTokens [e,e,hit] p).isNone)
  let joined := edit e "type out = rose\n    our x.left_label u = \"明示左\""
    "our x.left_label u = \"型は既定\""
  let some joinedP := runPrelude [joined,hit] (q joined) | throw (IO.userError "mixed origin")
  require "type default and explicit method need not share an authored block"
    ((readReleaseTokens [joined,hit] joinedP).any fun t =>
      joinedP.release.left.ty.origin.isDefault && !joinedP.release.left.body.origin.isDefault &&
      t.left.typeAt.row != t.left.bodyAt.row &&
      slice joined t.left.typeAt "rose" && slice joined t.left.bodyAt "\"型は既定\"")
