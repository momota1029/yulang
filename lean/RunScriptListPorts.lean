import Fresh.ScriptCenters
import Fresh.ScriptListPort
import Lean.Data.Json

/-! Compare list payloads at different positions: passed to a
    continuation, returned from an operation arm or selected at a
    conditional. All possible arms constrain the same output. -/
namespace Fresh.ScriptList.ComparePorts
open ScriptCenters
open Lean (Json toJson)

inductive Arm where
  | independent
  | reply
  | returnArg
  | branch (left useArg : Bool)

def arms : List Arm :=
  [.independent,.reply,.returnArg,.branch false false,.branch false true,
    .branch true false,.branch true true]

def payload (t : Base) (a b : Nat) : String × String :=
  match t with
  | .int => ("int",s!"[{a},{b}]")
  | .rat => ("rat",s!"[{a},{b}]")
  | .float => ("float",s!"[{a},{b}]")
  | .bool => ("bool","[true,false]")
  | .str => ("str","[\"a\",\"b\"]")

def Arm.source (a b : Nat) (arm : Arm) : String :=
  let pair := s!"k [{a}] + k [{b}]"
  match arm with
  | .independent => pair
  | .reply => "k xs + k xs"
  | .returnArg => "xs"
  | .branch true flag => s!"if {flag}: xs else: {pair}"
  | .branch false flag => s!"if {!flag}: {pair} else: xs"

def source (t : Base) (arm : Arm) (a b : Nat) :=
  let (name,arg) := payload t a b
  s!"act batch:\n    our change: list {name} -> list int\n" ++
  "my h(a:[batch] list int) = catch a:\n" ++
  s!"    batch::change xs, k -> {arm.source a b}\n    x -> x\n" ++
  s!"my work n =\n    say 100\n    my ys = batch::change {arg}\n    say ys[0]\n    ys\n" ++
  "my xs = h (work 0)\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

-- Pin 0 at the operation argument, 1 at its reply, 2 at the
-- normal return. Both arms flow to 3 via the operation arm's 4.
def permitted (t : Base) (arm : Arm) :=
  let edges := [(2,3),(4,3)] ++ match arm with
    | .independent => []
    | .reply => [(0,1)]
    | .returnArg => [(0,4)]
    | .branch true _ => [(0,5),(5,4)]
    | .branch false _ => [(4,5),(5,0)]
  (ScriptCenters.solve (both edges) [] [(0,t),(1,.int),(2,.int)]).result.isSome

def observe (arm : Arm) (a b : Nat) : List Nat × List Nat :=
  let xs : Buffer Nat := ⟨.leaf [a,b],trivial⟩
  let left : Buffer Nat := ⟨.leaf [a],trivial⟩
  let right : Buffer Nat := ⟨.leaf [b],trivial⟩
  -- 100 occurs before capture. Each resume prints its first item.
  match arm with
  | .independent | .branch _ false => ([100,a,b], read (merge left right))
  | .reply => ([100,a,a], read (merge xs xs))
  | .returnArg | .branch _ true => ([100], read xs)

def compare : IO Unit := do
  for t in Base.names do
    for arm in arms do
      let ok := permitted t arm
      for (a,b) in [(0,0),(1,2),(2,1),(3,4)] do
        let (writes,answers) := if ok then observe arm a b else ([],[])
        IO.println (Json.mkObj [("source",toJson (source t arm a b)),("reject",toJson (!ok)),
          ("writes",toJson writes),("answers",toJson answers)]).compress

end Fresh.ScriptList.ComparePorts

def main := Fresh.ScriptList.ComparePorts.compare
