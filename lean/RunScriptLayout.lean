import Fresh.ScriptLayoutReplay
import Lean.Data.Json

/-! Compile a single recursive step and reuse its instructions when
    returning from both resumptions. The layout checks apply even
    when the recursive path is never taken. -/
namespace Fresh.ScriptLayout.Compare
open Run
open ScriptList (Chunk)
open Lean (Json toJson)

-- Register 0 is the recursive result. Registers 1 and 2 hold its
-- copy and double. The optional accumulator 3 is shared and reads
-- register 4 (the restored depth) on each return.
def body (counter : Bool) : List Job :=
  [⟨⟨0,.copy⟩,0,1,false⟩] ++
  (if counter then [⟨⟨3,.add⟩,3,3,false⟩, ⟨⟨3,.add⟩,4,3,false⟩] else []) ++
  [⟨⟨1,.add⟩,1,2,false⟩,⟨⟨1,.select⟩,2,0,false⟩]

def compile (counter seq : Bool) (demand : Option Bool) : Option (List Code) :=
  let pins := fun kind => (if seq == kind then [0] else []) ++
                          (if demand == some kind then [1] else [])
  let c : Constraints := ⟨pins true,3 :: 4 :: pins false,[]⟩
  Replay.compile c 0 0 (body counter)

def resume (image : List Code) (counter seq : Bool) (depth keep a b : Nat) : IO (List Nat) := do
  let seed := fun (x : Nat) => if seq then (Value.seq (.leaf [x]) : Cell Nat) else .atom x
  let init := fun (n i : Nat) =>
    if i < 3 then seed 0 else if i == 4 then .atom n else .atom 0
  let stack : List (Replay.Window (Cell Nat)) := (List.range' 1 depth).map fun n =>
    ⟨fun i => i != 3,init n,fun _ => n == keep⟩
  let block := Replay.machine ⟨Nat.add,fun _ => 0⟩ (body counter) image
  let some (values,last) := Replay.replay block 0 0 stack [seed a,seed b] (init 0)
    | throw (IO.userError "invalid specialized layout")
  let answers := values.flatMap fun v => match v with
    | .atom y => [y]
    | .seq t => Chunk.flatten [t]
  let .atom visits := last 3 | throw (IO.userError "invalid counter")
  return if counter then answers ++ [visits] else answers

def source (counter seq : Bool) (demand : Option Bool) (depth keep a b : Nat) :=
  let seed := if seq then "[ask::get()]" else "ask::get()"
  let check := match demand with
    | none => ""
    | some true => "    my check: list int = v\n"
    | some false => "    my check: int = v\n"
  let pair := if seq then s!"finish {a} + finish {b}" else s!"[finish {a},finish {b}]"
  "act ask:\n    our get: () -> int\n" ++
  "my suspend(a:[ask] _) = catch a:\n    ask::get(), k -> k\n    x -> (\\_ -> x)\n" ++
  (if counter then "my $visits = 0\n" else "") ++
  s!"my grow n = if n==0: {seed} else:\n    my v = grow(n-1)\n" ++ check ++
  (if counter then "    &visits = $visits + $visits + n\n" else "") ++
  s!"    say n\n    if n=={keep}: v else: v+v\nmy finish = suspend(grow {depth})\n" ++
  (if counter then s!"my values = {pair}\nmy xs = [..values, $visits]\n" else s!"my xs = {pair}\n") ++
  "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def compare (counter : Bool) : IO Unit := do
  for seq in [false,true] do
    for demand in [none,some true,some false] do
      let image := compile counter seq demand
      for depth in [:7] do
        for keep in [:depth+1] do
          for (a,b) in [(1,2),(0,3)] do
            let src := source counter seq demand depth keep a b
            let (writes,answers) ← match image with
              | none => pure ([],[])
              | some code => do
                let answers ← resume code counter seq depth keep a b
                let trace := List.range' 1 depth
                pure (trace ++ trace,answers)
            IO.println (Json.mkObj [("source",toJson src),("reject",toJson image.isNone),
              ("writes",toJson writes),("answers",toJson answers)]).compress

end Fresh.ScriptLayout.Compare

def main (args : List String) : IO Unit :=
  match args with
  | [] => Fresh.ScriptLayout.Compare.compare false
  | ["--shared"] => Fresh.ScriptLayout.Compare.compare true
  | _ => throw (IO.userError "expected [--shared]")
