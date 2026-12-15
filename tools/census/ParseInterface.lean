import Yulang.ParseInterface

/-! Compare the regular CLI against the same resolver used in ParseInterface.sound. -/
open Yulang.UnifiedInference.ParseInterface

private def arguments : Args String
  | .item => "char"
  | .error => "str_error"
  | .pos => "(int, int)"
  | .snap => "(str, int, int)"

private def choices (i : Slot) : List (Option String) :=
  [none, some (arguments i), some (match i with
    | .item => "str"
    | .error => "char"
    | .pos => "(int, str)"
    | .snap => "(str, int, bool)")]

private def probe (cli : String) (file : System.FilePath) (row : String)
    (supplied : Args (Option String)) : IO Unit := do
  let want := (resolve supplied arguments).isSome
  IO.FS.writeFile file ("use std::text::parse::*\nour scan (): [" ++ row ++
    "] char = parse::item()\n")
  let run ← IO.Process.output { cmd := cli, args := #["check", "--types", file.toString] }
  let accepted := run.exitCode == 0 && run.stdout == "scan: () -> [parse] char\n" &&
    run.stderr.isEmpty
  let rejected := run.exitCode == 1 && run.stdout.isEmpty &&
    run.stderr.endsWith ": InconsistentTypes\n"
  unless (if want then accepted else rejected) do
    throw (IO.userError s!"{row}: expected accept={want}, got {run.stdout}{run.stderr}")
  IO.println s!"\"{row}\",{want}"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected the path to the Y3 CLI")
  IO.println "row,accepted"
  IO.FS.withTempDir fun dir => do
    let check := probe cli (dir / "probe.yu")
    check "parse" (fun _ => none)
    for x in choices .item do
      for e in choices .error do
        for p in choices .pos do
          for s in choices .snap do
            let row := "parse " ++ String.intercalate " " ([x,e,p,s].map (·.getD "_"))
            check row fun
              | .item => x
              | .error => e
              | .pos => p
              | .snap => s
