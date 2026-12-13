import Fresh.ScriptLayoutRun
import Lean.Data.Json

/-! Compile a single recursive step and reuse its instructions when
    returning from both resumptions. The layout checks apply even
    when the recursive path is never taken. -/
namespace Fresh.ScriptLayout.Compare
open Run
open ScriptList (Chunk)
open Lean (Json toJson)

def body (flag : Bool) : List Job :=
  [⟨⟨0,.copy⟩,0,1,false⟩,⟨⟨1,.add⟩,1,2,false⟩,⟨⟨1,.select⟩,2,0,flag⟩]

def compile (seq : Bool) (demand : Option Bool) : Option (List Code) :=
  let pins := fun kind => (if seq == kind then [0] else []) ++
                          (if demand == some kind then [1] else [])
  let c : Constraints := ⟨pins true,pins false,[]⟩
  specialize (Run.generate c (body false)) ((body false).map Job.site)

def resume (image : List Code) (seq : Bool) (depth keep x : Nat) : IO (List Nat) := do
  let init : Cell Nat := if seq then .seq (.leaf [x]) else .atom x
  let mut s := fun (_ : Nat) => init
  for i in [1:depth+1] do
    let some t := runImage ⟨Nat.add,fun _ => 0⟩ image (body (i == keep)) s
      | throw (IO.userError "invalid specialized layout")
    s := t
  return match s 0 with
    | .atom y => [y]
    | .seq t => Chunk.flatten [t]

def source (seq : Bool) (demand : Option Bool) (depth keep a b : Nat) :=
  let seed := if seq then "[ask::get()]" else "ask::get()"
  let check := match demand with
    | none => ""
    | some true => "    my check: list int = v\n"
    | some false => "    my check: int = v\n"
  let pair := if seq then s!"finish {a} + finish {b}" else s!"[finish {a},finish {b}]"
  "act ask:\n    our get: () -> int\n" ++
  "my suspend(a:[ask] _) = catch a:\n    ask::get(), k -> k\n    x -> (\\_ -> x)\n" ++
  s!"my grow n = if n==0: {seed} else:\n    my v = grow(n-1)\n" ++ check ++
  s!"    say n\n    if n=={keep}: v else: v+v\nmy finish = suspend(grow {depth})\n" ++
  s!"my xs = {pair}\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def compare : IO Unit := do
  for seq in [false,true] do
    for demand in [none,some true,some false] do
      let image := compile seq demand
      for depth in [:7] do
        for keep in [:depth+1] do
          for (a,b) in [(1,2),(0,3)] do
            let src := source seq demand depth keep a b
            let (writes,answers) ← match image with
              | none => pure ([],[])
              | some code => do
                let left ← resume code seq depth keep a
                let right ← resume code seq depth keep b
                let trace := List.range' 1 depth
                pure (trace ++ trace,left ++ right)
            IO.println (Json.mkObj [("source",toJson src),("reject",toJson image.isNone),
              ("writes",toJson writes),("answers",toJson answers)]).compress

end Fresh.ScriptLayout.Compare

def main := Fresh.ScriptLayout.Compare.compare
