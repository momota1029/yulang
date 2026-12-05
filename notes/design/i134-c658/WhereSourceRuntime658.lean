import ActualWhereWindows658
import PacketChecks658

open C658 C658SourceWhere
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

private def entry := include_str "fixtures/producer-entry.yu"
private def base := include_str "fixtures/producer-child.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def files (child : OriginalFile) : List OriginalFile := [⟨"e.yu",entry.toUTF8⟩,child]
private def require (s : String) (pass : Bool) : IO Unit :=
  if pass then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let some (hc,wc) := readOriginalWhere closedFile closedBlock | throw (IO.userError "closed unread")
  let some (hv,wv) := readOriginalWhere capturedFile capturedBlock | throw (IO.userError "capture unread")
  require "both written where clauses are found at the actual original byte windows"
    (wc == [closedClause] && wv == [capturedClause])
  require "cyclic abstract field affects the captured-argument probe but not the closed one"
    (!seenWhereCycle hc (.record "w" (.cycle 4)) wc &&
      seenWhereCycle hv (.record "w" (.cycle 4)) wv &&
      !seenWhereCycle hv (.record "w" (.nominal "T")) wv)
  let normal := files ⟨"h.yu",base.toUTF8⟩
  require "literal fallback still implements the where-free fragment, not the abstract guard extension"
    ((runReport normal q).isSome && (runReport (files closedFile) q).isNone &&
      (runReport (files capturedFile) q).isNone)
