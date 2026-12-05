import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Occurrence656

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def e := include_str "fixtures/ordinary-kept.yu"
private def h := include_str "fixtures/ingress-public.yu"
private def hidden := include_str "fixtures/ingress-private.yu"
private def atCall : OriginalOccurrence := ⟨"e.yu",15⟩
private def bundle (entry child : String) : List OriginalFile :=
  [⟨"e.yu",entry.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def ordinary (v : FinalView655) : Option OriginalObservation654 :=
  match v.ruling with
  | .prior t =>
    match t.retained.priority with
    | .role o => some o
    | .upper _ => none
  | _ => none

private def elected (o : OriginalObservation654) : Option ScopedTypedWhere654 :=
  match o.result.judgment with
  | .elected k => some k
  | _ => none

private def kept (o : OriginalObservation654) (want : List String) : Bool :=
  (elected o).any fun p =>
    (match p.decision with
      | .kept h => h.headerSite.path == "h.yu" && h.binderSite.lo == 24
      | _ => false) &&
    p.inputs.source.argument.body.lower == want &&
    p.inputs.source.visible.length == 1 &&
    o.result.ready.isSome && o.release.isSome

def main : IO Unit := do
  let normal := bundle e h
  let pure := bundle (e.replace "my f () = E::o()" "my f () = true") h
  let privateCase := bundle e hidden
  let amb := bundle e (h ++ "\n" ++ h)
  let original := (runFinalView655 normal atCall).bind ordinary
  let pureResult := (runFinalView655 pure atCall).bind ordinary
  require "full original ordinary call keeps the visible authored row head, release, and ready dictionary"
    (original.any (fun a => checkObservation normal atCall a && kept a ["E"]))
  require "effect removal keeps the identical written head and yields the empty row"
    (pureResult.any (fun a => checkObservation pure atCall a && kept a []))
  require "the my impl remains loaded and checked but does not become a visible candidate"
    (((runFinalView655 privateCase atCall).bind ordinary).any fun a =>
      checkObservation privateCase atCall a && a.result.ready.isNone && a.release.isSome &&
        (elected a).any (fun p => p.decision == .noMatch &&
          p.inputs.source.loaded.length == 1 && p.inputs.source.visible.isEmpty))
  require "duplicated visible heads at distinct source windows are ambiguous, not selected"
    (((runFinalView655 amb atCall).bind ordinary).any fun a =>
      checkObservation amb atCall a && a.result.ready.isNone && a.release.isSome &&
        (elected a).any fun p => p.decision == .ambiguous &&
          match p.inputs.source.visible with
          | [x,y] => x.headerSite != y.headerSite
          | _ => false)
  require "the same loaded ordinary source does not accept its earlier producer as the consumer"
    ((runFinalView655 normal ⟨"e.yu",14⟩).isNone)
