import Fresh.ScriptEcho
import Lean.Data.Json

/-! Compare call-site freezing and rank checks for multi-shot arms.
    The VM runs each accepted script, including a write before dispatch,
    an update before the first resume and another on each return. -/
namespace Fresh.Effect.Echo.Script.Compare
open Lean (Json toJson)

structure State where
  shared : Nat
  writes : List Nat
  answers : List Nat

inductive Choice where
  | skip
  | direct
  | alias
  | twice
  | guessed

def Choice.source : Choice → String
  | .skip => "[]"
  | .direct => "k x"
  | .alias => "k y"
  | .twice => "(k y + k x)"
  | .guessed => "k 1"

def Choice.body (choice : Choice) (next : Body State (Pick 0)) : Body State (Pick 0) :=
  let y : Pick 0 := .bind .payload (.var 0)
  match choice with
  | .skip => next
  | .direct => .resume .payload next
  | .alias => .resume y next
  | .twice => .resume y (.resume .payload next)
  | .guessed => .resume (.lit .int) next

def source (initial : Nat) (flag : Bool) (a b : Choice) :=
  "act relay:\n    our echo: 'a -> 'a\n" ++
  s!"my $shared={initial}\nmy h(a:[relay] _) = catch a:\n" ++
  "    relay::echo x,k -> {&shared=$shared+1; my y=x; " ++
  s!"(if {flag}: {a.source} else: {b.source}) + k x" ++ "}\n" ++
  "my work n =\n    say 100\n    my v:int=relay::echo $shared\n" ++
  "    say v\n    &shared=$shared+1\n    [v,$shared]\n" ++
  "my xs=h (work 0)\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def compare : IO Unit := do
  let choices : List Choice := [.skip,.direct,.alias,.twice,.guessed]
  for a in choices do
    for b in choices do
      for flag in [false,true] do
        let last : Body State (Pick 0) := .resume .payload .done
        let arm : Body State (Pick 0) := .step (fun s => {s with shared := s.shared+1})
          (.branch (fun _ => flag) (a.body last) (b.body last))
        for initial in [0,1,42] do
          let k := fun (_ : Unit) (s : State) =>
            State.mk (s.shared+1) (s.writes ++ [initial]) (s.answers ++ [initial,s.shared+1])
          let out := run k (erase arm) ⟨initial,[100],[]⟩
          IO.println (Json.mkObj [("source",toJson (source initial flag a b)),
            ("reject",toJson (!check arm)),("writes",toJson out.writes),
            ("answers",toJson out.answers)]).compress

end Fresh.Effect.Echo.Script.Compare

def main := Fresh.Effect.Echo.Script.Compare.compare
