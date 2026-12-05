import Yulang.GeneralDeclarativeI65I74SurfaceA2I134NominalDict654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def str (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""

private def edit (f : OriginalFile) (a b : String) : OriginalFile :=
  {f with bytes := ((str f).replace a b).toUTF8}

private def o (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((str f).splitOn "\n\n").length⟩

private def build (e h : OriginalFile) : Option (ScopedTypedWhere654 × Option ReadyWhereDict654) := do
  let .elected p ← runScopedWhere [e,h] (o e) | none
  return (p,readReadyDictionary [e,h] (o e) p)

def main (args : List String) : IO Unit := do
  let old := args[0]!
  let fresh := args[1]!
  let e : OriginalFile := ⟨"entry.yu", ← IO.FS.readBinFile (old ++ "/entry.yu")⟩
  let h : OriginalFile := ⟨"rowgood.yu", ← IO.FS.readBinFile (fresh ++ "/where-nominal.yu")⟩
  let root := edit e "role Visit 'x 'y:\n    our x.view: 'y -> str"
    "role Visit 'x 'y:\n    type out\n    our x.view: 'y -> out"
  let some (p,some (.nominal w)) := build root h | throw (IO.userError "typed visible nominal where")
  require "constructor result comes from the original selected impl's explicit nominal member"
    (!w.member.output.defaulted && !w.member.bodyDefaulted &&
      w.member.output.nominal == "rose" && w.member.tag == "one" &&
      h.bytes.extract w.member.output.site.lo w.member.output.site.hi == "rose".toUTF8 &&
      h.bytes.extract w.member.bodyAt.lo w.member.bodyAt.hi == "rose::one".toUTF8 &&
      w.clauses.length == 1)
  let wrong := edit h "rose::one" "rose::ones"
  require "full original constructor token is compared, not a prefix"
    ((build root wrong).any (fun (q,d) => q.decision == p.decision && d.isNone))
  let mismatched := edit h "type out = rose" "type out = azure"
  require "a different valid output type cannot supply the old literal body"
    ((build root mismatched).any (fun (q,d) => q.decision == p.decision && d.isNone))
  let base := edit root "    type out\n    our x.view: 'y -> out"
    "    type out = rose\n    our x.view: 'y -> out\n    our x.view y = rose::one"
  let defaulted := edit h "    type out = rose\n    our x.view y = rose::one" "    my view = \"helper\""
  require "original type and method defaults preserve both declaration token windows"
    ((build base defaulted).any fun (_,d) =>
      match d with
      | some (.nominal result) => result.member.output.defaulted && result.member.bodyDefaulted &&
        result.member.output.site.path == base.path && result.member.bodyAt.path == base.path &&
        base.bytes.extract result.member.output.site.lo result.member.output.site.hi == "rose".toUTF8 &&
        base.bytes.extract result.member.bodyAt.lo result.member.bodyAt.hi == "rose::one".toUTF8
      | _ => false)
  let withOtherDefault := edit base "role Visit 'x 'y:\n    type out = rose"
    "role Visit 'x 'y:\n    type out = azure"
  require "explicit impl member overrides role output default without changing selected implementation"
    ((build withOtherDefault h).any fun (_,d) =>
      match d with
      | some (.nominal result) => !result.member.output.defaulted && result.member.output.nominal == "rose"
      | _ => false)
