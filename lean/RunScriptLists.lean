import Fresh.ScriptList
import Lean.Data.Json

/-! All finite search trees through height two, with rejection, two
    distinct values, and an observable write at every visited node. -/
namespace Fresh.ScriptList.Compare
open Effect Logic
open Lean (Json toJson)

def s : Search 0 := ⟨raw ⟨0,0⟩,raw ⟨0,1⟩,by
  intro h
  have := congrArg (fun m => m.key.op) h
  contradiction⟩

def output : Mark 0 := raw ⟨1,0⟩

inductive Plan where
  | result (x : Nat)
  | miss
  | choice (l r : Plan)

def plans : Nat → List Plan
  | 0 => [.result 1,.result 2,.miss]
  | n+1 =>
    let branch := plans n
    plans 0 ++ branch.flatMap (fun l => branch.map (.choice l))

def Plan.trace : Plan → Trace 0 Nat
  | .result x => .ask output x fun _ => .ret x
  | .miss => .ask output 0 fun _ => .ask s.reject 0 fun _ => .ret 0
  | .choice l r => .ask output 3 fun _ => .ask s.pick 0 fun bit =>
      if bit = 0 then l.trace else r.trace

def Plan.source : Plan → String
  | .result x => "{say " ++ toString x ++ "; " ++ toString x ++ "}"
  | .miss => "{say 0; flip::reject()}"
  | .choice l r => "{say 3; if flip::coin() " ++ l.source ++ " else " ++ r.source ++ "}"

def observe : Trace 0 (List Nat) → Option (List Nat × List Nat)
  | .ret xs => some ([],xs)
  | .ask k x f => do
    if k ≠ output then none else
      let (ws,xs) ← observe (f 0)
      return (x::ws,xs)

def header := "act flip:\n    our coin: () -> bool\n    our reject: () -> never\n" ++
  "our all_paths(action: [flip] _) = catch action:\n" ++
  "    flip::coin(), k -> all_paths(k true) + all_paths(k false)\n" ++
  "    flip::reject(), _ -> []\n    v -> [v]\n"

def examples : IO Unit := do
  for plan in plans 2 do
    let some (writes,answers) := observe (Logic.collect s plan.trace)
      | throw (IO.userError "unexpected residual operation")
    let source := header ++ "my xs = all_paths " ++ plan.source ++
      "\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"
    IO.println (Json.mkObj [("source",toJson source),("writes", toJson writes),
      ("answers",toJson answers)]).compress

end Fresh.ScriptList.Compare

def main := Fresh.ScriptList.Compare.examples
