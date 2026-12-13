import Fresh.ScriptPacket
import Lean.Data.Json

/-! When the first guard matches, its bare resume drops the inner
    handler for the second send. On a miss the inner handler travels
    with the continuation. The outer handler always reinstalls itself. -/
namespace Fresh.Effect.Packet.Script
open Lean (Json toJson)

structure Pair where
  left : Nat
  right : Nat
  reverse : Bool

def Pair.code (p : Pair) :=
  let x := s!"left:{p.left}"
  let y := s!"right:{p.right}"
  "{" ++ (if p.reverse then y ++ "," ++ x else x ++ "," ++ y) ++ "}"

def Pair.layout (p : Pair) : Layout Bool 2 :=
  if p.reverse then ⟨fun i => i == 0, fun b => if b then 0 else 1⟩
  else ⟨fun i => i == 1, fun b => if b then 1 else 0⟩

def Pair.values (p : Pair) (b : Bool) := if b then p.right else p.left

abbrev Results := Trace 0 (List (Nat × Nat))

def compare (p q : Pair) : Results :=
  let op : Mark 0 := raw ⟨0,0⟩
  let atSite := fun i : Nat => if i = 0 then p else q
  let packets := fun i => pack (atSite i).layout (atSite i).values
  let work : Results := .ask op 0 fun a => .ask op 1 fun b => .ret [(a,b)]
  let inner := compiled op (fun i => (atSite i).layout) packets
    (fun v => v false == 0) .ret (fun v k => k (v true)) work
  let both := fun (next : Results → Results) (t : Results) =>
    compiled op (fun i => (atSite i).layout) packets (fun _ => true) .ret
      (fun v k => (next (k (v false))).bind fun xs =>
        (next (k (v true))).bind fun ys => .ret (xs ++ ys)) t
  -- The source contains two sends. Any third request fails the comparison.
  both (both id) inner

def source (p q : Pair) :=
  "act choose:\n    our pair: {left: int, right: int} -> int\n" ++
  "my both(a:[choose] _) = catch a:\n" ++
  "    choose::pair {left, right}, k -> both (k left) + both (k right)\n" ++
  "my small(a:[choose] _) = catch a:\n" ++
  "    choose::pair {left, ..p}, k if left == 0 -> k p.right\n" ++
  s!"my work() =\n    my a=choose::pair {p.code}\n    my b=choose::pair {q.code}\n" ++
  "    say a\n    say b\n    [a * 10 + b]\nmy xs=both (small (work()))\n" ++
  "xs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def cases (offset : Nat) : List Pair :=
  [0,offset+1,offset+2].flatMap fun x =>
    [offset+1,offset+3].flatMap fun y => [⟨x,y,true⟩, ⟨x,y,false⟩]

def check : IO Unit := do
  for p in cases 0 do
    for q in cases 3 do
      let .ret out := compare p q | throw (IO.userError "unhandled request")
      IO.println (Json.mkObj [("source",toJson (source p q)),
        ("writes",toJson (out.flatMap fun (x,y) => [x,y])),
        ("answers",toJson (out.map fun (x,y) => 10*x+y))]).compress

end Fresh.Effect.Packet.Script

def main := Fresh.Effect.Packet.Script.check
