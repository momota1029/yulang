import Yulang.RecursiveForwarding

/-! Compare recursive permission crossings with the ordinary CLI. The
number of validation steps bounds the trace observer only. -/
open Yulang.Directed Yulang.UnifiedInference
open QualifiedExecution.RecursiveForwarding
open PartialEvaluation (thenDo done)

private abbrev T := PartialEvaluation.Result 1 Nat Nat .atom

private def strip (visible : Bool) : Nat → T → T
  | 0, _ => .pure none
  | fuel+1, t =>
    applyLayer (s := .atom) (n := 1) (Key := Nat) (Atom := Nat)
      ⟨[.protect 0 (if visible then allowAll else allowNone)], 0,
        fun _ k => strip visible fuel (k 0)⟩ t

private def tick (v : Nat) : T := .request (raw 0) 0 (fun _ => done (v+1))

private def bounce (visible : Bool) (layers fuel : Nat) : Nat → T
  | 0 => done (0 : Nat)
  | n+1 =>
    let t := thenDo (thenDo (bounce visible layers fuel n) tick) tick
    (List.range layers).foldl (fun acc _ => strip visible fuel acc) t

private def count : T → Option Nat
  | .pure none => none
  | .pure (some _) => some 0
  | .request m _ k => do
      guard (m = raw 0)
      return 1 + (← count (k 0))

private def source (n layers : Nat) (visible : Bool) : String :=
  let f := if visible then "f: int -> [tick] int" else "f"
  let handlers := String.join (List.replicate layers "strip: ")
  "act tick:\n    our ping: () -> ()\n    our pong: () -> ()\n" ++
  "my strip(a: [tick] _) = catch a:\n    tick::ping(), k -> strip(k ())\n    v -> v\n" ++
  "my count(a: [tick] _) = catch a:\n    tick::ping(), k -> 1 + count(k ())\n    _ -> 0\n" ++
  s!"my bounce(n: int, {f}, x) = if n == 0: x else: {handlers}f (f (bounce(n - 1, f, x)))\n" ++
  s!"count: bounce({n}, " ++ "\\x -> { tick::ping(); x + 1 }, 0)\n"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  IO.println "depth,layers,visible,count"
  IO.FS.withTempDir fun dir => do
    let file := dir / "callback.yu"
    for n in [0,1,2,3,7,11] do
      for layers in [1,2] do
        for visible in [false,true] do
          let some expected := count (bounce visible layers (2*n+1) n)
            | throw (IO.userError "cut or incorrect operation")
          unless expected == (if visible then 0 else 2*n) do
            throw (IO.userError "incorrect callback count")
          IO.FS.writeFile file (source n layers visible)
          let got ← IO.Process.output {cmd := cli, args := #["run","--depth","64","--print-roots",file.toString]}
          unless got.exitCode == 0 && got.stdout == s!"run roots [{expected}]\n" && got.stderr.isEmpty do
            throw (IO.userError s!"{n},{layers},{visible} expected {expected} got {got.stdout} {got.stderr}")
          IO.println s!"{n},{layers},{visible},{expected}"
