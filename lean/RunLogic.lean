import Fresh.LogicTotal
import Fresh.RecursiveExport
import Fresh.HandlerExport

/-! The oracle evaluates the source group and collects source traces.
    The consumer splits compiled actions, one observation at a time. -/
namespace Fresh.Effect.Logic.Export
open Branch Branch.Machine.Export
open Fresh.Mono.Native.Arm
open Lean (Json toJson)

def search : Search 1 :=
  ⟨raw ⟨1,0⟩, raw ⟨1,1⟩, by intro eq; cases congrArg (fun m => m.key.op) eq⟩

def bit : Mark 1 := raw ⟨2,0⟩
def num : Mark 1 := raw ⟨2,1⟩

def rules : Rules 1 := [
  ⟨bit,17,.payload,.boolean,7,3⟩,
  ⟨num,17,.choose 0 (-13),.zero,9,4⟩]

def oracle : Nat → Trace 1 (List Result) → IO Json
  | 0, _ => throw (IO.userError "unexamined continuation")
  | depth+1, trace => do
    match trace with
    | .ret xs =>
      let ys ← xs.mapM fun x => do
        match x with
        | .ok v => pure (value v)
        | _ => throw (IO.userError "unexpected failure")
      return tag "Values" (toJson ys)
    | .ask o x k =>
      let mut answers := #[]
      for i in [0,1,7] do
        let next ← oracle depth (k i)
        answers := answers.push (toJson (i,next))
      return tag "Request" (.arr #[mark o,toJson (x != 0),.arr answers])

def program (action : Term 1) : IO Unit := do
  let src : Fresh.Mono.Native.Arm.Source 1 := {
    defs := {
      names := [17]
      param := fun _ => .plain (.var 7)
      body := fun _ => .one (.ret .input) }
    body := action
    allow := .only [2]
    rules := rules }
  let some p := src.compile | throw (IO.userError "rejected program")
  let t := view (original rules src.defs [] 8) true (action.run {})
  let expected ← oracle 8 (collect search t)
  IO.println (Json.mkObj [
    ("defs",Fresh.Mono.Export.definitionsJson src.defs),
    ("code",instr p.action),("expected",expected)]).compress

def cases : IO Unit := do
  let pick : Term 1 := .send search.pick false
  let fail : Term 1 := .send search.reject false
  let protectedPick : Term 1 := .send ⟨search.pick.key,fun _ => -1⟩ true
  let other : Term 1 := .send (raw ⟨3,0⟩) false
  for b in [true,false] do
    for o in [bit,num] do
      let decide : Term 1 := .send o b
      for first in [pick,fail,decide,other,protectedPick] do
        for last in [pick,fail,decide,.tagged "answer" decide] do
          program (.bind first last)
          program (.bind pick (.bind first (.bind last (.var 1))))
          program (.casesOf (.isZero pick)
            (.cons (.bit true) first none (.cons (.bit false) last none .nil)))

end Fresh.Effect.Logic.Export

def main : IO Unit := Fresh.Effect.Logic.Export.cases
