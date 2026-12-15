import Yulang.DeclaredFields

/-! Compare a request crossing an optional prior boundary and a declared
field with both front doors of the compiler. No continuation is resumed. -/
open Yulang Directed UnifiedInference PartialEvaluation QualifiedExecution

private def answer (prior : Bool) : Option Nat := do
  let o : Occurrence 2 Nat := protect 0 (if prior then allowNone else allowAll) (raw 7)
  let f : Val 2 Nat Nat (.arrow .atom .atom) := fun _ => .request o 0 done
  let call := DeclaredFields.cross 1 (· == 7) f
  let .request mark _ _ := call (done (0 : Nat)) | none
  return if Capturable [7] mark then 1 else 2

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  let header := "act ask:\n    our get: () -> int\nmy source () = ask::get()\n"
  let suffix := ": ask::get(), k -> k 2\n"
  IO.println "owner,prior,answer"
  IO.FS.withTempDir fun dir => do
    let path := dir / "stored.yu"
    for (owner,prior,body) in [
        ("enum",false,"enum task = defer (() -> [ask] int)
our inside (t:task) = case t: task::defer f -> catch f(): ask::get(), k -> 1
catch inside (task::defer source)"),
        ("struct",false,"struct task {run: () -> [ask] int}
our inside (t:task) = catch t.run(): ask::get(), k -> 1
catch inside (task {run:source})"),
        ("struct",true,"struct task 'e {run: () -> [ask,'e] int}
our inside (t:task 'e) = catch t.run(): ask::get(), k -> 1
our relay f = inside (task {run:f})
catch relay source")] do
      let some result := answer prior | throw (IO.userError "missing request")
      let types := if prior then
        "inside: task 'e -> ['e] int\nrelay: (() -> ['e] int) -> ['e] int\n"
        else "inside: task -> int\n"
      IO.FS.writeFile path (header ++ body ++ suffix)
      for (cmd, flag, out) in [("check", "--types", types),
          ("run", "--print-roots", s!"run roots [{result}]\n")] do
        let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
        unless got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty do
          throw (IO.userError s!"{owner}, expected {out}, got {got.stdout}{got.stderr}")
      IO.println s!"{owner},{prior},{result}"
