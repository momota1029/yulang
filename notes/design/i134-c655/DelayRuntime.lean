import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Final655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def bytes (f : OriginalFile) (site : FileSite) (s : String) : Bool :=
  site.path == f.path && f.bytes.extract site.lo site.hi == s.toUTF8

def main (args : List String) : IO Unit := do
  let root := args.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let entry ← rd "delay-entry" "e.yu"
  let child ← rd "delay-child" "h.yu"
  let fs := [entry,child]
  let some view := runFinalView655 fs (q entry) | throw (IO.userError "generated result")
  let .delayed r := view.ruling | throw (IO.userError "not mixed")
  let some stage := r.delayed | throw (IO.userError "no delayed pair")
  let .reopened up actual (some down) := stage.evidence | throw (IO.userError "failed to reopen")
  let some dictionary := view.generatedDictionary | throw (IO.userError "missing closed dictionary")
  require "authored dependency opens only from the provider nominal ore, not requested output e"
    (actual == "ore" && up.child.ty.nominal == "ore" && down.child.ty.nominal == "e" &&
      down.child.body.text == "実引数" && stage.plan.expected == "e")
  require "both original where spellings and provider type/literal survive"
    (bytes child stage.plan.provider.span "    where Carry(e, item = 'gen)" &&
      bytes child stage.plan.consumer.span "    where Deliver('gen, result = e)" &&
      bytes entry up.tokens.typeAt "ore" && bytes entry up.tokens.bodyAt "\"素材\"" &&
      bytes entry down.tokens.typeAt "e" && bytes entry down.tokens.bodyAt "\"実引数\"")
  require "generated ready dictionary has original literal and separate value and covariant row wires"
    (checkFinalView655 fs (q entry) view && dictionary.member.value == "通常" &&
      dictionary.valueWitnesses.length == 3 && dictionary.rowEdges.length == 6 &&
      bytes entry dictionary.valuePair.receiver "{n: j a}" &&
      bytes child dictionary.valuePair.pattern "({n: 'a})" &&
      dictionary.row.argument.body.lower == ["E"])
  require "bogus early consumer input does not pass a submitted readiness tape"
    (!checkFinalView655 fs (q entry)
      {view with generatedDictionary := some {dictionary with actualInput := "e"}})
  let other ← rd "delay-wrong-expected-child" "h.yu"
  let some different := runFinalView655 [entry,other] (q entry) | throw (IO.userError "named mismatch")
  require "changed named expectation preserves election and reopening but removes the closed dictionary"
    (different.generatedDictionary.isNone && match different.ruling with
    | .delayed result =>
      result.source.decision == r.source.decision &&
      (result.delayed.any fun d => d.evidence == stage.evidence)
    | _ => false)
  let self ← rd "delay-self-child" "h.yu"
  require "fresh alias with no source basis is kept but its dependent input is not opened"
    ((runFinalView655 [entry,self] (q entry)).any fun out =>
      out.generatedDictionary.isNone && match out.ruling with
      | .delayed result =>
        result.source.decision == r.source.decision &&
        (result.delayed.any fun d => d.evidence == .selfOnly)
      | _ => false)
  let blocked ← rd "delay-blocked-entry" "e.yu"
  require "an unfulfilled producer with original own where does not supply its apparent output"
    ((runFinalView655 [blocked,child] (q blocked)).any fun out =>
      out.generatedDictionary.isNone && match out.ruling with
      | .delayed x => x.delayed.any (fun d => d.evidence == .providerNotClosed "e")
      | _ => false)
  let bad ← rd "delay-row-alias-child" "h.yu"
  require "using the return row as a generated ordinary input falls outside this exact slice"
    ((runFinalView655 [entry,bad] (q entry)).isNone)
  let two ← rd "delay-two-entry" "e.yu"
  let twin ← rd "delay-actual-twin" "g.yu"
  require "two visible matching heads are ambiguous before either provider is opened"
    ((runFinalView655 [two,child,twin] (q two)).any fun out =>
      out.generatedDictionary.isNone &&
      match out.ruling with | .delayed x => x.source.decision == .ambiguous && x.delayed.isNone | _ => false)
  let k2 ← rd "child-k2" "g.yu"
  require "old ordinary K2 in a visible sibling preempts delayed materialization"
    ((runFinalView655 [two,child,k2] (q two)).any fun out =>
      out.generatedDictionary.isNone &&
      match out.ruling with | .delayed x => x.source.decision == .rejectedK2 && x.delayed.isNone | _ => false)
  let hidden := {k2 with bytes := ((txt k2).replace "our impl" "my impl").toUTF8}
  require "the same private sibling remains loaded but cannot demand K2 or provide the dictionary"
    ((runFinalView655 [two,child,hidden] (q two)).any fun out =>
      out.generatedDictionary.isSome &&
      match out.ruling with | .delayed x => x.source.inputs.source.loaded.length == 2 | _ => false)
  let upper ← rd "delay-upper-entry" "e.yu"
  require "upper field precedes even an admitted generated-role source variant"
    ((runFinalView655 [upper,child] (q upper)).any fun out =>
      out.generatedDictionary.isNone && match out.ruling with
      | .prior x =>
        x.releaseTokens.isSome &&
          (match x.retained.priority with | .upper a => a.callable | _ => false)
      | _ => false)
  let forged := {dictionary.valuePair with pattern := {dictionary.valuePair.pattern with path := entry.path}}
  require "an erased-looking generated dictionary cannot cite a different first-position head file"
    (!checkFinalView655 fs (q entry) {view with generatedDictionary := some {dictionary with valuePair := forged}})
