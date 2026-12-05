import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperAttested655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (x : OriginalFile) : String := (String.fromUTF8? x.bytes).getD ""
private def edit (f : OriginalFile) (old new : String) : OriginalFile :=
  {f with bytes := ((txt f).replace old new).toUTF8}
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def window (f : OriginalFile) (s : FileSite) (t : String) : Bool :=
  s.path == f.path && f.bytes.extract s.lo s.hi == t.toUTF8

def main (args : List String) : IO Unit := do
  let root := args.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let head ← rd "child" "h.yu"
  let entry ← rd "field" "e.yu"
  let fs := [entry,head]
  let some a := runAttestedPriority655 fs (q entry) | throw (IO.userError "original upper tokens")
  let some tape := a.releaseTokens | throw (IO.userError "no release tokens")
  require "upper producer exposes all four original default type and UTF-8 body bytes"
    (checkAttestedPriority655 fs (q entry) a &&
      window entry tape.left.typeAt "e" && window entry tape.right.typeAt "e" &&
      window entry tape.left.bodyAt "\"左\"" && window entry tape.right.bodyAt "\"右\"")
  let g := edit entry "impl L e" "impl L e:\n    type a = e\n    our x.l u = \"左実\""
  require "explicit written upper producer override is not confused with the older default"
    ((runAttestedPriority655 [g,head] (q g)).any (fun out =>
      out.releaseTokens.any fun ts =>
        window g ts.left.bodyAt "\"左実\"" && window g ts.left.typeAt "e" &&
        out.retained.producer.any fun p => !p.release.left.ty.origin.isDefault &&
          !p.release.left.body.origin.isDefault && p.release.right.body.origin.isDefault))
  let col ← rd "collision" "e.yu"
  require "collision also supplies source producer bytes but still no consumer wire"
    ((runAttestedPriority655 [col,head] (q col)).any fun out =>
      out.retained.wire.isNone && out.releaseTokens.any fun t => window col t.right.bodyAt "\"右\"")
  let brokenRight := {tape.right.bodyAt with lo := tape.right.bodyAt.lo+1}
  let wrongRight := {tape.right with bodyAt := brokenRight}
  let wrongTape := {tape with right := wrongRight}
  require "one-byte shift into the original literal invalidates submitted producer attestation"
    (!checkAttestedPriority655 fs (q entry) {a with releaseTokens := some wrongTape})
  let badHead ← rd "child-private-fault" "h.yu"
  require "static failure is never given producer windows supplied by an old clean packet"
    ((runAttestedPriority655 [entry,badHead] (q entry)).any fun out =>
      out.releaseTokens.isNone && !checkAttestedPriority655 [entry,badHead] (q entry)
        {out with releaseTokens := some tape})
  let late := edit entry "role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"右\"\n\n" ""
  let late := edit late "role V 'x 'y:" ("role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"右\"\n\nrole V 'x 'y:")
  require "late right default token is read from the actual relocated declaration"
    ((runAttestedPriority655 [late,head] (q late)).any fun out =>
      out.releaseTokens.any fun t =>
        window late t.right.bodyAt "\"右\"" && t.right.bodyAt.lo > tape.right.bodyAt.lo)
