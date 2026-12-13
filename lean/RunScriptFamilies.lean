import Fresh.ScriptPorts
import Lean.Data.Json

/-! Differential test for §5.1a, §5.4 and §5.5. A callback can cross
    an inner delimiter before the outer handler resumes it twice.
    The second request is always in the outer action. -/
namespace Fresh.Interval.UnionFlow.Ports.Compare
open Lean (Json toJson)

structure Case where
  expose : Bool
  strict : Bool
  firstText : Bool
  secondText : Bool
  aText : Bool
  bText : Bool
  answers : Bool × Bool

-- True denotes a string, false an integer. The inner receiver only
-- accepts integers. The outer receiver can be strict or unrestricted.
def permitted (c : Case) : Bool :=
  let p : System Bool := {
    seeds := [(0,c.firstText),(1,c.secondText),(6,false),(7,c.answers.1),(8,c.answers.2)]
    bans := [(2,!c.aText),(3,!c.bText),(4,true)] ++ if c.strict then [(5,true)] else [] }
  let key : Effect.Key := ⟨0,0⟩
  let first : Request := ⟨key, if c.expose then [] else [0], some 0, some 2⟩
  let second : Request := ⟨key, [], some 1, some 3⟩
  let inner : Handler := ⟨0,key,9,10,[4],[6]⟩
  let outer : Handler := ⟨1,key,11,12,[5],[7,8]⟩
  let residual := if c.expose then [] else [first]
  valid (generate p (channels [first] inner ++ channels (residual ++ [second]) outer))

def source (c : Case) : String :=
  let literal := fun (t : Bool) (n : Nat) => if t then "\"x\"" else toString n
  let ty := fun (t : Bool) => if t then "str" else "int"
  let arg := if c.expose then "(f: int -> [channel _ _] _)" else "f"
  let check := if c.strict then "my t:int=x; " else ""
  let rhs := fun (t : Bool) (s : String) => if t then "0" else s
  "act channel 'a 'b:\n    our transfer: 'a -> 'b\n" ++
  "my inner(a:[channel _ _] _) = catch a:\n" ++
  "    channel::transfer x,k -> {my t:int=x; say 90; k 8}\n" ++
  s!"my call {arg} = inner (f 0)\n" ++
  "my h(a:[channel _ _] _) = catch a:\n" ++
  "    channel::transfer x,k -> {" ++ check ++ "say 80; h(k " ++
  literal c.answers.1 1 ++ ") + h(k " ++ literal c.answers.2 2 ++ ")}\n" ++
  "my work n =\n    say 100\n" ++
  s!"    my a:{ty c.aText}=call (\\_ -> channel::transfer {literal c.firstText 3})\n" ++
  s!"    say {rhs c.aText "a"}\n" ++
  s!"    my b:{ty c.bText}=channel::transfer {literal c.secondText 4}\n" ++
  s!"    say {rhs c.bText "b"}\n    [{rhs c.aText "a"}*10+{rhs c.bText "b"}]\n" ++
  "my xs=h (work 0)\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

-- Once before capture, then once for each branch of the saved suffix.
def observe (c : Case) : List Nat × List Nat :=
  let pair := fun (t : Bool) => if t then [0,0] else [1,2]
  let xs := if c.expose then [8] else pair c.aText
  let ys := pair c.bText
  let writes := [100,if c.expose then 90 else 80] ++ xs.flatMap fun a => a :: 80 :: ys
  (writes, xs.flatMap fun a => ys.map fun b => 10*a+b)

def compare : IO Unit := do
  let bits := [false,true]
  for (expose,strict) in bits.flatMap (fun a => bits.map (a,·)) do
    for (x,y) in bits.flatMap (fun a => bits.map (a,·)) do
      for (a,b) in bits.flatMap (fun a => bits.map (a,·)) do
        for reply in bits.flatMap (fun a => bits.map (a,·)) do
          let c := Case.mk expose strict x y a b reply
          let ok := permitted c
          let (writes,answers) := if ok then observe c else ([],[])
          IO.println (Json.mkObj [("source",toJson (source c)),("reject",toJson (!ok)),
            ("writes",toJson writes),("answers",toJson answers)]).compress

end Fresh.Interval.UnionFlow.Ports.Compare

def main := Fresh.Interval.UnionFlow.Ports.Compare.compare
