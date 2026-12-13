import Fresh.ScriptOrigin
import Lean.Data.Json

/-! Read the same operation words at their source, through a shared
    procedure and through a second forwarding procedure. One handler
    consumes a single operation. Also test one fewer delimiter. -/
namespace Fresh.ScriptOrigin.Compare
open Lean (Json toJson)

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs => [0::xs, 1::xs]

def edgesFor (size : Nat) := (List.range (size-1)).map fun i => (i,i+1)

def rejected (ops : List Nat) (layers depth : Nat) :=
  let regions : Regions := fun a => if a.length == layers then edgesFor ops.length else []
  let sites : List Request := ops.zipIdx.map fun (op,i) =>
    ⟨op,List.replicate layers 0 ++ [i],fun _ => false⟩
  let arms : List Arm := ((ops.take depth).map fun k => ⟨k,fun _ => true⟩).reverse
  !(remaining regions sites arms).isEmpty

def enclose : Nat → String → String
  | 0,x => x
  | n+1,x => "both (" ++ enclose n x ++ ")"

def script (ops : List Nat) (layers depth : Nat) :=
  let expr := String.intercalate "+" (ops.map fun k => if k == 0 then "ask::one()" else "ask::two()")
  let work := "my work(x:'a):int = " ++ expr ++ "\n"
  let (defs,call) := match layers with
    | 0 => ("",expr)
    | 1 => (work,"work true")
    | _ => ("my relay(x:'a):int = work((x,x))\n" ++ work,"relay 42")
  "act ask:\n    our one: () -> int\n    our two: () -> int\n" ++
  "my both(a:[ask] _) = catch a:\n" ++
  "    ask::one(), k -> {say 2; k 2}\n    ask::two(), k -> {say 7; k 7}\n" ++
  defs ++ "my xs=[" ++ enclose depth call ++ "]\n" ++
  "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def check : IO Unit := do
  for n in [1:5] do
    for ops in words n do
      let replies := ops.map fun k => if k == 0 then 2 else 7
      for layers in [:3] do
        for depth in [n-1,n] do
          let reject := rejected ops layers depth
          unless reject == (depth < n) do throw (IO.userError "inconsistent suffix")
          IO.println (Json.mkObj [("source", toJson (script ops layers depth)),
            ("reject", toJson reject), ("writes", toJson replies),
            ("answers", toJson [replies.sum])]).compress

end Fresh.ScriptOrigin.Compare

def main := Fresh.ScriptOrigin.Compare.check
