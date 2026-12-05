import NegativeFiles
import PureData
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OrdinaryNegative657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (name : String) (p : Bool) : IO Unit :=
  if p then IO.println ("PASS " ++ name) else throw (IO.userError name)

private def ordinary (v : FinalView655) : Option OriginalObservation654 := do
  let .prior b := v.ruling | none
  let .role o := b.retained.priority | none
  return o

private def checkPhysical (s : C657.Side) (o : OriginalObservation654) : Bool :=
  match o.result.judgment with
  | .elected p =>
    let v := p.inputs.source.visible
    (match s with
    | .hidden => p.decision == .noMatch && p.inputs.source.loaded.length == 1 && v.isEmpty
    | .ourPub | .pubOur =>
      p.decision == .ambiguous && (match v with
      | [a,b] => a.headerSite.row == 0 && a.headerSite.lo == 0 &&
          b.headerSite.row == 1 && b.headerSite.lo == 49 &&
          a.head.visibility != b.head.visibility
      | _ => false)) &&
    checkObservation (C657.files s) C656OrdinaryData.q o &&
    o.result.ready.isNone && o.release.isSome
  | _ => false

private def cleanPure (o : OriginalObservation654) : Bool :=
  match o.result.judgment with
  | .elected p =>
    p.decision == .kept C656OrdinaryArgument.actualHead &&
    p.inputs.source.argument.body.lower.isEmpty &&
    p.inputs.source.argument.callSite.lo == 541 &&
    o.result.ready.isSome && o.release.isSome &&
    checkObservation C657Pure.bundle C657Pure.q o
  | _ => false

def main : IO Unit := do
  for s in [C657.Side.hidden,.ourPub,.pubOur] do
    let f := C657.files s
    let res := (runFinalView655 f C656OrdinaryData.q).bind ordinary
    require (reprStr s ++ " actual final: exact visibility/ambiguity, no dictionary, earlier release")
      (res.any (checkPhysical s))
  let pureObserved := (runFinalView655 C657Pure.bundle C657Pure.q).bind ordinary
  require "pure full 565-byte source: same written head, empty actual row, ready dictionary" (pureObserved.any cleanPure)
  let eff := C656OrdinaryData.bundle
  let empty := C657Pure.bundle
  let q := C656OrdinaryData.q
  let some [x] := writeReceipts eff q | throw (IO.userError "nonempty receipt missing")
  let some [y] := writeReceipts empty q | throw (IO.userError "empty receipt missing")
  require "own original row reports accepted, cross-file replacement rejected"
    (checkReceipt eff q x && checkReceipt empty q y &&
      !checkReceipt empty q x && !checkReceipt eff q y)
  require "one removed or reversed covariance edge both rejected as exact physical reports"
    (let shifted := x.edges.map fun e => if e.low == .argument && e.high == .head
      then {e with low := .head,high := .argument,fromSite := e.intoSite,intoSite := e.fromSite}
      else e
     !checkReceipt eff q {x with edges := x.edges.dropLast} &&
      !checkReceipt eff q {x with edges := shifted})
