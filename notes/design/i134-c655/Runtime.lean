import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperWire655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (x : OriginalFile) : String := (String.fromUTF8? x.bytes).getD ""
private def edit (f : OriginalFile) (src dst : String) : OriginalFile :=
  {f with bytes := ((txt f).replace src dst).toUTF8}
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def bytes (f : OriginalFile) (atSite : FileSite) (expected : String) : Bool :=
  f.path == atSite.path && f.bytes.extract atSite.lo atSite.hi == expected.toUTF8

private def verdict (fs : List OriginalFile) (f : OriginalFile) :=
  runPriority655 fs (q f)

def main (args : List String) : IO Unit := do
  let root := args.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let h ← rd "child" "h.yu"
  let field ← rd "field" "e.yu"
  let f := [field,h]
  let some (.upper (.checked s r (.field n b))) := verdict f field | throw (IO.userError "field")
  let upper := UpperAnswer655.checked s r (.field n b)
  require "original upper field wins with the separately bound real row argument"
    (checkPriority655 f (q field) (.upper upper) && r.body.lower == ["E"] &&
      bytes field s.terminal.argumentAt "x" && bytes field r.callbackAt "E::o()" &&
      s.terminal.argumentAt == r.argumentAt)
  require "original member and UTF-8 literal windows are different"
    (bytes field n.site "v" && bytes field b.site "\"上段・本文\"" && n.site != b.site)
  require "ordinary upper wire keeps only the actual argument's three row flows"
    ((readUpperWire655 upper).any fun w =>
      w.seed == .seed r.callbackAt &&
      w.rowEdges == [(.seed r.callbackAt,.copiedSource r.constructorAt),
        (.copiedSource r.constructorAt,.argument r.argumentAt),
        (.argument r.argumentAt,.copiedSource r.constructorAt)])
  require "declaration and field-row binder each have the original separate location"
    (bytes field r.declarationAt "'r" && bytes field r.fieldAt "'r" &&
      r.declarationAt != r.fieldAt &&
      (r.operationAt.any fun a => bytes field a.1 "E" && bytes field a.2 "o"))
  let pure ← rd "field-pure" "e.yu"
  require "writing a pure callback keeps the upper result and gives the empty lower row"
    (match verdict [pure,h] pure with
    | some (.upper (.checked _ data (.field _ _))) => data.body.lower.isEmpty && data.operationAt.isNone
    | _ => false)
  let missing ← rd "field-missing" "e.yu"
  let badCallback ← rd "field-bad-callback" "e.yu"
  let absentArgument ← rd "field-empty-argument" "e.yu"
  require "unsupported upper member is not fabricated as a plain role"
    ((verdict [missing,h] missing).isNone)
  require "unbacked operation and unknown callback argument are not typed upper results"
    ((verdict [badCallback,h] badCallback).isNone && (verdict [absentArgument,h] absentArgument).isNone)
  let badChild ← rd "child-private-fault" "h.yu"
  require "loaded private static fault precedes a missing argument and yields no wire"
    (match verdict [absentArgument,badChild] absentArgument with
    | some (.upper (.staticRejected bad)) => bad.faults.length == 2 &&
        (readUpperWire655 (.staticRejected bad)).isNone &&
        bad.faults.all fun d => d.implementation.site.path == badChild.path
    | _ => false)
  require "changed occurrence cannot submit the original answer"
    (!checkPriority655 f {q field with row := (q field).row+1} (.upper upper))
  let forgedArg := {r.argumentAt with path := h.path}
  require "forged original row argument file is rejected"
    (!checkPriority655 f (q field) (.upper (.checked s {r with argumentAt := forgedArg} (.field n b))))
  let nominal ← rd "nominal" "e.yu"
  let some (.upper (.checked ns nr (.companion nm nb nf nt))) := verdict [nominal,h] nominal
    | throw (IO.userError "nominal")
  let nu := UpperAnswer655.checked ns nr (.companion nm nb nf nt)
  require "nominal companion actually reads the original declaring field, method, body and enum tag"
    (checkPriority655 [nominal,h] (q nominal) (.upper nu) &&
      bytes nominal nm.site "v" && bytes nominal nb.site "\"名目・本文\"" &&
      bytes nominal nf.site "tag" && bytes nominal nt.site "t" &&
      bytes nominal ns.terminal.receiverAt "U { tag: e::t }")
  let collision ← rd "collision" "e.yu"
  let some (.upper (.checked cs cr (.collision cf cm ct))) := verdict [collision,h] collision
    | throw (IO.userError "collision")
  let cu := UpperAnswer655.checked cs cr (.collision cf cm ct)
  require "nominal field and same-named companion collide at two distinct original windows with no wire"
    (checkPriority655 [collision,h] (q collision) (.upper cu) && cf.spelling == "v" &&
      cm.spelling == "v" && cf.site != cm.site &&
      bytes collision cf.site "v" && bytes collision cm.site "v" && (readUpperWire655 cu).isNone)
  require "swapping the genuine collision sites cannot pass the canonical checker"
    (!checkPriority655 [collision,h] (q collision) (.upper (.checked cs cr (.collision cm cf ct))))
  let wrongTag ← rd "nominal-bad-tag" "e.yu"
  let duplicate ← rd "nominal-duplicate" "e.yu"
  require "wrong tag and duplicate owner have no nominal evidence"
    ((verdict [wrongTag,h] wrongTag).isNone && (verdict [duplicate,h] duplicate).isNone)
  let ordinary ← rd "ordinary" "e.yu"
  let some (.role obs) := verdict [ordinary,h] ordinary | throw (IO.userError "ordinary")
  require "ordinary path replays exactly the prior C654 observer"
    (checkPriority655 [ordinary,h] (q ordinary) (.role obs) &&
      observeOriginal [ordinary,h] (q ordinary) == some obs)
  let k ← rd "child-k2" "h.yu"
  let some (.role kobs) := verdict [ordinary,k] ordinary | throw (IO.userError "old K2")
  require "ordinary original K2 remains distinct from both admitted upper variants"
    ((match kobs.result.judgment with | .elected p => p.decision == .rejectedK2 | _ => false) &&
      (match verdict [field,k] field with | some (.upper a) => a.callable | _ => false) &&
      (match verdict [collision,k] collision with
      | some (.upper (.checked _ _ (.collision ..))) => true | _ => false))
  let unloaded := edit badChild "my impl" "our impl"
  let badTwin := {unloaded with path := "unused.yu"}
  require "unloaded bad implementation cannot change an upper outcome"
    (verdict [field,h,badTwin] field == some (.upper upper))
  let wrongUTF := edit field "上段・本文" "他所・本文"
  require "same-width source literal change invalidates old upper member proof"
    (!checkPriority655 [wrongUTF,h] (q wrongUTF) (.upper upper))
