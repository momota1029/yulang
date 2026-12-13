import Fresh.ScriptTransfer
import Lean.Data.Json

/-! Check the call-site transfer and return order with four observable
    tags. The handler's own request makes dropping a suffix observable
    even when both resumes skip the normal return arm. -/
namespace Fresh.ScriptTransfer.Compare
open ScriptSlice ScriptReinstall
open Lean (Json toJson)

def tags (flag : Bool) (n : Nat) := if flag then [n] else []

def action (pre post : Bool) :=
  let ops := tags pre 1 ++ [0] ++ tags post 2
  Row.frame ((List.range (ops.length-1)).map fun i => (i,i+1)) (List.range ops.length)
    (fun i _ => ops[i]?.getD 0) (fun _ => .leaf [⟨0,fun _ => false⟩])

def visible (i : Nat) := i == 0

def script (pre post value shared left right : Bool) (depth : Nat) :=
  let body := (if pre then "more::get(1)+" else "") ++ "ask::get()" ++
    (if post then "+more::get(2)" else "")
  let call := if shared then "work(42)" else body
  let run := (List.range depth).foldl (fun s _ => "outer(" ++ s ++ ")") "perform(42)"
  "act ask:\n    our get: () -> int\nact more:\n    our get: int -> int\n" ++
  (if shared then "my work(x:'a):int = " ++ body ++ "\n" else "") ++
  "my h(a:[ask] _) = catch a:\n    ask::get(), k -> more::get(3) + " ++
  (if left then "h(k 1)" else "k 1") ++ " + " ++ (if right then "h(k 2)" else "k 2") ++ "\n" ++
  (if value then "    x -> x + more::get(4)\n" else "") ++
  "my outer(a:[more] _) = catch a: more::get x, k -> {say x; k 5}\n" ++
  "my perform(x:'a):int = h(" ++ call ++ ")\n" ++
  "my xs=[" ++ run ++ "]\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def generate : IO Unit := do
  let bits := [false,true]
  for pre in bits do
    for post in bits do
      let row := action pre post
      let suffix := cut 0 visible row
      let enters := extra 1 ⟨row, fun i => i == 1, [⟨0,0⟩]⟩
      let again := extra 2 ⟨suffix, fun i => i == 2, [⟨0,0⟩]⟩
      unless transparent suffix visible && (enters.contains 0 == pre) && again.isEmpty do
        throw (IO.userError "unexpected nested interception")
      for value in bits do
        for shared in bits do
          for left in bits do
            for right in bits do
              let result := tags value 4
              let run (wrap : Bool) := slots suffix ++ if wrap then result else []
              let writes := tags pre 1 ++ [3] ++ run left ++ run right
              let answer := 3 + 5 * (writes.length + (tags pre 1).length)
              for depth in [writes.length-1,writes.length] do
                IO.println (Json.mkObj [
                  ("source", toJson (script pre post value shared left right depth)),
                  ("reject", toJson (decide (depth < writes.length))), ("writes", toJson writes),
                  ("answers", toJson [answer])]).compress

end Fresh.ScriptTransfer.Compare

def main := Fresh.ScriptTransfer.Compare.generate
