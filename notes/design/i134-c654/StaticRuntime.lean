import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Static654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""

private def edit (f : OriginalFile) (a b : String) : OriginalFile :=
  {f with bytes := ((txt f).replace a b).toUTF8}

private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩

def main (args : List String) : IO Unit := do
  let root := args.head!
  let a : OriginalFile := ⟨"entry.yu", ← IO.FS.readBinFile (root ++ "/entry.yu")⟩
  let good : OriginalFile := ⟨"rowgood.yu", ← IO.FS.readBinFile (root ++ "/rowgood.yu")⟩
  let clean := readOriginalStatic [a,good] (q a)
  require "original typed row example has no static method fault"
    (clean.any (fun p => p.faults.isEmpty && p.methods.impls.length > 1))
  let noBody := edit good "our x.view y = \"行・一\"" "my view = \"helper\""
  require "same name in legal my helper does not implement the method"
    ((readOriginalStatic [a,noBody] (q a)).any (fun v =>
      v.faults.length == 1 && v.faults.any (fun d => d.kind == .missing && d.method.name == "view")))
  let unrelated := edit good "our x.view" "our x.other"
  let hidden := edit unrelated "our impl" "my impl"
  let fs := [a,hidden]
  let some bad := readOriginalStatic fs (q a) | throw (IO.userError "read loaded hidden diagnostic")
  require "loaded private original impl diagnoses both missing and unexpected methods"
    (bad.faults.length == 2 && bad.faults.any (fun d => d.kind == .missing && d.signature.name == "view") &&
      bad.faults.any (fun d => d.kind == .unexpected && d.method.name == "other"))
  require "private diagnostic is in original child bytes, not transformed head"
    (bad.faults.all (checkedFault fs) && bad.faults.any (fun d =>
      d.method.site.path == hidden.path &&
      hidden.bytes.extract d.method.site.lo d.method.site.hi == "other".toUTF8))
  let extra := {good with bytes := ((txt good).trimAsciiEnd.toString ++
    "\n    my spacer = \"先行\"\n    our x.other y = \"余分\"\n").toUTF8}
  require "helper preceding extra own body preserves UTF-8 method offset"
    ((readOriginalStatic [a,extra] (q a)).any (fun r => r.faults.length == 1 &&
      r.faults.any (fun d => d.kind == .unexpected && d.method.name == "other" &&
        extra.bytes.extract d.method.site.lo d.method.site.hi == "other".toUTF8)))
  let eDefault := edit a "role Visit 'x 'y:\n    our x.view: 'y -> str"
    "role Visit 'x 'y:\n    our x.view: 'y -> str\n    our x.view y = \"既定値\""
  require "role default prevents missing despite helper-only impl"
    ((readOriginalStatic [eDefault,noBody] (q eDefault)).any (·.faults.isEmpty))
  let noCtor := edit a "my packet = relay { run: toss }" "my packet = true"
  require "diagnosis survives unavailable argument reconstruction"
    ((guardedInput [noCtor,hidden] (q noCtor)).isNone &&
      (readOriginalStatic [noCtor,hidden] (q noCtor)).any (fun r => r.faults == bad.faults))
  let noCall := edit a "my finalized = ({n: loop prepared}).view (packet)" "my finalized = true"
  require "same ordinal without method-call syntax has no diagnostic"
    ((readOriginalStatic [noCall,hidden] (q noCall)).isNone)
  let whereBad := edit hidden "    our x.other" "    where LeftLabel('effect)\n    our x.other"
  require "statically bad method found before row binder is scoped as where input"
    ((readOriginalStatic [a,whereBad] (q a)).any (fun r => r.faults.length == 2))
  let fake := {hidden with path := "unseen.yu"}
  require "unread wrong implementation is inert"
    (readOriginalStatic [a,good,fake] (q a) == clean)
