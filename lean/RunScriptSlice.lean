import Fresh.ScriptSlice
import Lean.Data.Json

/-! Compare nested, repeated calls and multi-shot continuations with
    the ordinary script checker and VM. The two calls export the same
    slot for each operation but have distinct paths to those slots. -/
namespace Fresh.ScriptSlice.Compare
open Lean (Json toJson)

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs => [0::xs, 1::xs]

def linear (ops : List Nat) : Row :=
  .frame ((List.range (ops.length-1)).map fun i => (i,i+1)) (List.range ops.length)
    (fun i _ => ops[i]?.getD 0) (fun _ => .leaf [⟨0,fun _ => false⟩])

def pair (row : Row) (both : Bool) : Row :=
  .frame (if both then [(0,1)] else []) [0,1] (fun _ => id) (fun _ => row)

def consume (t : Row) (ops : List Nat) : Row :=
  residual t ((ops.map fun k => ⟨k, fun j => j == k⟩).reverse)

def script (ops : List Nat) (body call : String) (depth : Nat) :=
  let expr := String.intercalate "+" (ops.map fun k => if k == 0 then "ask::one()" else "ask::two()")
  let run := (List.range depth).foldl (fun s _ => "once(" ++ s ++ ")") call
  "act ask:\n    our one: () -> int\n    our two: () -> int\n" ++
  "my once(a:[ask] _) = catch a:\n" ++
  "    ask::one(), k -> {say 2; k 2}\n    ask::two(), k -> {say 7; k 7}\n" ++
  "my fan(a:[ask] _) = catch a:\n" ++
  "    ask::one(), k -> k 3 + k 5\n    ask::two(), k -> k 7 + k 11\n" ++
  "my work(x:'a):int = " ++ expr ++ "\n" ++
  "my run(x:'a):int = " ++ body ++ "\n" ++
  "my select(x:'a,b:bool):int = if b: run x else: run (x,x)\n" ++
  "my xs=[" ++ run ++ "]\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def check (ops : List Nat) (body : String) (t : Row) (path : List Nat) (extra : Nat) : IO Unit := do
  let replies := path.map fun k => if k == 0 then 2 else 7
  for (call,row) in [("run 1",t),("select(1,true)",pair t false),
                       ("select(1,false)",pair t false)] do
    for n in [path.length-1,path.length] do
      let reject := !(slots (consume row (path.take n))).isEmpty
      unless reject == (n < path.length) do throw (IO.userError "inconsistent slice")
      IO.println (Json.mkObj [("source", toJson (script ops body call n)),
        ("reject", toJson reject), ("writes", toJson replies),
        ("answers", toJson [extra + replies.sum])]).compress

def generate : IO Unit := do
  for n in [1:4] do
    for ops in words n do
      let row := linear ops
      check ops "work x + work (x,x)" (pair row true) (ops ++ ops) 0
      if let first::rest@(_::_) := ops then
        let suffix := consume row [first]
        check ops "fan(work x)" (pair suffix true) (rest ++ rest) (if first == 0 then 8 else 18)

end Fresh.ScriptSlice.Compare

def main := Fresh.ScriptSlice.Compare.generate
