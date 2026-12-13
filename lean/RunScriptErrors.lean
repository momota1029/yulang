import Fresh.ScriptError
import Lean.Data.Json

/-! Resume the same suspended wrap twice. Compare the returned values
    and the order of writes, for both a direct wrap and a nested up. -/
namespace Fresh.Effect.Errors.Script
open Lean (Json toJson)

inductive Fault where
  | missing (x : Nat)
  | denied (x : Nat)
  | other (x : Nat)

def file : Entry 0 Fault := ⟨raw ⟨1,0⟩,
  fun x => if x % 2 = 0 then .missing (x / 2) else .denied (x / 2)⟩

def table : Table 0 Fault := [file, ⟨raw ⟨1,1⟩, .other⟩]
def links : List (Link 0 Fault) :=
  [⟨raw ⟨0,0⟩, file, fun x => 2*x⟩, ⟨raw ⟨0,1⟩, file, fun x => 2*x+1⟩]

inductive Branch where
  | ok | missing | denied | other

def Branch.code (x : Nat) : Branch → String
  | .ok => toString x
  | .missing => s!"fail fs_err::missing {x}"
  | .denied => s!"fail (fs_err::denied {x})"
  | .other => s!"app_err::other {x}"

def Branch.run (x : Nat) : Branch → Trace 0 (Option Nat)
  | .ok => .ret (some x)
  | .missing => .ask (raw ⟨0,0⟩) x fun _ => .ret none
  | .denied => .ask (raw ⟨0,1⟩) x fun _ => .ret none
  | .other => .ask (raw ⟨1,1⟩) x fun _ => .ret none

def observe : Option (Except Fault Nat) → Trace 0 (List (Nat × Nat))
  | some (.ok x) => .ret [(100,x)]
  | some (.error (.missing x)) => .ret [(101,x+10)]
  | some (.error (.denied x)) => .ret [(102,x+20)]
  | some (.error (.other x)) => .ret [(103,x+30)]
  | none => .ret []

def run (a b : Branch) (x : Nat) (nested : Bool) :=
  let choice : Mark 0 := raw ⟨2,0⟩
  let t := Trace.ask choice 0 fun r => if r = 1 then a.run x else b.run (x+1)
  let handled := if nested then wrap table (up links t) else wrap (links.map Link.entry ++ table) t
  (handled.bind observe).handle choice (fun _ => true) .ret fun _ k =>
    (k 1).bind fun ys => (k 0).bind fun zs => .ret (ys ++ zs)

def source (a b : Branch) (x : Nat) (nested : Bool) :=
  let promote := if nested then "app_err::up: " else ""
  "error fs_err:\n    missing int\n    denied int\n" ++
  "error app_err:\n    file from fs_err\n    other int\n" ++
  "act choice:\n    our pick: () -> bool\n" ++
  "my both(a:[choice] _) = catch a:\n    choice::pick(), k -> k true + k false\n" ++
  s!"my work() = if choice::pick(): {a.code x} else: {b.code (x+1)}\n" ++
  s!"my read() = case (app_err::wrap: {promote}work()):\n" ++
  "    ok x -> {say 100; [x]}\n    err e -> case e:\n" ++
  "        app_err::other x -> {say 103; [x+30]}\n        app_err::file f -> case f:\n" ++
  "            fs_err::missing x -> {say 101; [x+10]}\n" ++
  "            fs_err::denied x -> {say 102; [x+20]}\n" ++
  "my xs=both (read())\nxs\nmy $total=0\nfor x in xs: &total=$total+x\n$total"

def compare : IO Unit := do
  let branches : List Branch := [.ok,.missing,.denied,.other]
  for a in branches do
    for b in branches do
      for nested in [false,true] do
        for x in [0,3,42] do
          let .ret out := run a b x nested | throw (IO.userError "unhandled request")
          unless out.length == 2 do throw (IO.userError "lost a resumption")
          IO.println (Json.mkObj [("source",toJson (source a b x nested)),
            ("writes",toJson (out.map Prod.fst)),("answers",toJson (out.map Prod.snd))]).compress

end Fresh.Effect.Errors.Script

def main := Fresh.Effect.Errors.Script.compare
