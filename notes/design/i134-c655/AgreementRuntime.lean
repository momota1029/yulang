import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayAgreement655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,(((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

def main (xs : List String) : IO Unit := do
  let root := xs.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let a ← rd "delay-entry" "e.yu"
  let h ← rd "delay-child" "h.yu"
  let fs := [a,h]
  let some view := runFinalView655 fs (q a) | throw (IO.userError "outside")
  let some obs := readAliasObserver655 fs (q a) view | throw (IO.userError "no observer")
  let [.issue grant,.openDemand use] := observedEvents655 view | throw (IO.userError "no issue/open")
  let some dict := view.generatedDictionary | throw (IO.userError "no dictionary")
  require "successful dictionary and opened receipt agree on both source sites and the actual intermediate type"
    (checkOpenedReceipt655 fs (q a) view obs grant && grant == use &&
      obs.output == grant.output && obs.input == grant.input && obs.selfInput.isNone &&
      obs.output.path == obs.input.path && obs.output.hi < obs.input.lo &&
      dict.actualInput == grant.nominal && dict.actualInput == "ore" &&
      dict.upstream.tokens.typeAt == grant.resolvedType)
  let bogusObs := {obs with output := obs.input,input := obs.output}
  let bogusGrant := {grant with output := grant.input,input := grant.output}
  require "swapping both same-spelling positions cannot make a false receipt agree with the original program"
    (checkGrantTrace655 [.issue bogusGrant,.openDemand bogusGrant] &&
      !checkOpenedReceipt655 fs (q a) view bogusObs bogusGrant &&
      !checkOpenedReceipt655 fs (q a) view bogusObs grant)
  let bad ← rd "delay-wrong-expected-child" "h.yu"
  let some mismatch := runFinalView655 [a,bad] (q a) | throw (IO.userError "mismatch")
  require "authentic opened receipt does not alone imply a generated dictionary"
    (checkOpenedReceipt655 [a,bad] (q a) mismatch obs grant && mismatch.generatedDictionary.isNone)
  let hSelf ← rd "delay-self-child" "h.yu"
  let some parked := runFinalView655 [a,hSelf] (q a) | throw (IO.userError "self")
  let some self := readAliasObserver655 [a,hSelf] (q a) parked | throw (IO.userError "self observer")
  require "parked original self port keeps its observer but neither grants nor produces a dictionary"
    (self.selfInput.isSome && checkAliasObserver655 [a,hSelf] (q a) parked self &&
      checkBoundGrantTrace655 [a,hSelf] (q a) parked [] && parked.generatedDictionary.isNone &&
      !checkOpenedReceipt655 [a,hSelf] (q a) parked self grant)
