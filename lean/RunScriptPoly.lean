import Fresh.ScriptPoly
import Lean.Data.Json

/-! Compare calls with growing opaque arguments, including output before
    capture and two explicit reinstallations of a shallow handler. -/
namespace Fresh.ScriptPoly.Compare
open Effect
open Lean (Json toJson)

abbrev State := Nat × Nat
def printOp : Effect.Mark 0 := Effect.raw ⟨0,0⟩
def readOp : Effect.Mark 0 := Effect.raw ⟨1,0⟩

def next (cross : Bool) (i : Fin 2) : Fin 2 :=
  if cross then (if i == 0 then 1 else 0) else i

def program (cross : Bool) (inc : Nat) : Group 2 0 State Nat Nat := fun i =>
  let tree : Arg 0 State Nat :=
    .pair .bound (if i == 0 then .bound else .atom fun _ => 1)
  let work := fun s : State => Effect.Trace.ask printOp s.1 fun _ =>
    .ask readOp 0 fun v => .ret (some (s.1,s.2+v))
  .branch (fun s => s.1 == 0) (.ret Prod.snd)
    (.call (next cross i) (.step work tree) (fun s => (s.1-1,s.2))
      (fun _ r => if i == 0 then r + inc else r + 3))

def both : Nat → Run 0 Nat → Run 0 Nat
  | 0,t => t
  | n+1,t => t.handle readOp (fun _ => true) .ret (fun _ k =>
      (both n (k 2)).bind fun
        | .returned a => thenReturn (both n (k 3)) (a + ·)
        | x => .ret x)

def observe : Run 0 Nat → Option (List Nat × Nat)
  | .ret (.returned r) => some ([], r)
  | .ask op a k =>
    if op = printOp then (observe (k 0)).map (fun (xs,r) => (a :: xs,r)) else none
  | _ => none

def name (i : Fin 2) := if i == 0 then "left" else "right"

def declaration (cross : Bool) (inc : Nat) (i : Fin 2) :=
  let pair := if i == 0 then "(x,x)" else "(x,1)"
  let post := if i == 0 then inc else 3
  s!"my {name i}(x:'a,n:int,t:int):int = if n==0: t else: {name (next cross i)}(" ++
    "{say n; " ++ pair ++ "},n-1,t+ask::get())+" ++ toString post ++ "\n"

def script (cross rev : Bool) (inc : Nat) (arg : String) (depth : Nat) :=
  let decl := declaration cross inc
  "act ask:\n    our get: () -> int\n" ++
  "my both(a:[ask] _) = catch a:\n    ask::get(), k -> both (k 2) + both (k 3)\n" ++
  (if rev then decl 1 ++ decl 0 else decl 0 ++ decl 1) ++
  s!"my xs=[both (left({arg},{depth},1)),both (right(true,{depth/2},2))]\n" ++
  "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def check : IO Unit := do
  for cross in [false,true] do
    for inc in [1,4] do
      let p := program cross inc
      unless accepted (fun _ => ⟨[true,true,true],true⟩) p do
        throw (IO.userError "incomplete signature")
      for depth in [:6] do
        let run := fun i s => observe (both depth (machine (entry p) 32 i s))
        let some (xs,a) := run 0 (depth,1) | throw (IO.userError "left failed")
        let some (ys,b) := run 1 (depth/2,2) | throw (IO.userError "right failed")
        for rev in [false,true] do
          for arg in ["1","\"seed\"","(1,true)","[1,2]"] do
            IO.println (Json.mkObj [
              ("source",toJson (script cross rev inc arg depth)),
              ("writes",toJson (xs ++ ys)), ("answers",toJson [a,b])]).compress

end Fresh.ScriptPoly.Compare

def main := Fresh.ScriptPoly.Compare.check
