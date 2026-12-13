import Fresh.ScalarCallsCost
import Fresh.RecursiveExport

/-! Compare the syntax path with a direct evaluator of the recursive
    group and nested caller. The source program supplies no type IDs. -/
namespace Fresh.Mono.Calls.Export
open Fresh.Effect.Branch.Regular.Nested.Args
open Source Link Link.Rec Mono.Export
open Lean (Json toJson)

def outcome : Outcome Value → Json
  | .ok v => tag "Ok" (valueJson v)
  | .timeout => .str "Timeout"
  | .stuck => .str "Stuck"

def parity : Definitions where
  names := [0,1,2,3]
  param := fun i => .plain (.var (4 + i))
  body := fun
    | 0 => .ifZero (.ret (.lit (.bit true))) (.call 1 .dec)
    | 1 => .ifZero (.ret (.lit (.bit false))) (.call 0 .dec)
    | 2 => .one (.ret .input)
    | _ => .one (.call 2 .input)

def src := "my even n = if n == 0: true else: odd (n - 1)\n" ++
  "my odd n = if n == 0: false else: even (n - 1)\nmy id x = x\nmy copy y = id y\n"

def exampleFor (text : String) (a : Term) (fs : List Nat) : IO Unit := do
  let names := #["even","odd","id","copy"]
  let rhs := fs.foldl (fun arg i => names[i]! ++ " (" ++ arg ++ ")") text
  let source := src ++ "my r = " ++ rhs ++ "\nmy r = id (copy r)\nid(r)"
  let body := Body.bind 1 ⟨a,fs⟩ (.bind 1 ⟨.var 1,[3,2]⟩ (.result ⟨.var 1,[2]⟩))
  let p := Calls.compile parity empty body
  let mut samples := #[]
  if let some compiled := p then
    for depth in [0,1,2,3,4,6,9,14] do
      let expected := Calls.run (parity.implementation [] depth) empty body
      if expected != compiled.run depth then throw (IO.userError source)
      samples := samples.push (toJson (depth,outcome expected))
  IO.println (Json.mkObj [("source",toJson source),
    ("image",toJson (p.map (imageJson ·.program.image))),("samples",.arr samples)]).compress

def cases : IO Unit := do
  for (text,t) in [("true",Term.bit true),("false",.bit false),("0",.num 0),
      ("1",.num 1),("5",.num 5),("-2",.num (-2)),(toString (2^150 : Nat),.num (2^150)),
      ("3 + 4",.add (.num 3) (.num 4)),("4 == 0",.zero (.num 4)),
      ("true + 1",.add (.bit true) (.num 1))] do
    for fs in [[],[0],[1],[2],[3],[2,0,3],[3,1,2],[1,0],[2,3,2,3]] do
      exampleFor text t fs

end Fresh.Mono.Calls.Export

def main := Fresh.Mono.Calls.Export.cases
