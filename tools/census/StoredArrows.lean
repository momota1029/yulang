import Yulang.StoredArrows

/-! Exhaust the closed bounds on two operations. Compare storage,
selection and invocation against the same residual check as the proof. -/
open Yulang Yulang.UnifiedInference.QualifiedExecution.MethodCallbacks

private def name (key : Nat) := if key == 1 then "ask" else "log"

private def row (keys : List Nat) := "[" ++ String.intercalate ", " (keys.map name) ++ "]"

private def rowPrefix (keys : List Nat) := if keys.isEmpty then "" else row keys ++ " "

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  IO.println "bound,request,invoke,accepted"
  IO.FS.withTempDir fun dir => do
    let path := dir / "stored.yu"
    for keys in [[], [1], [2], [1,2]] do
      for request in [0,1,2] do
        let actual := if request == 0 then [] else [request]
        let ok := admits (n := 1) keys (actual.map Directed.raw)
        let value := if request == 0 then "12" else name request ++ "::get()"
        for invoke in [false,true] do
          let body := if invoke then "f()" else "node::number 3"
          let src := "act ask:
    our get: () -> int
act log:
    our get: () -> int
enum node:
    number int
    inject (() -> " ++ row keys ++ " node)
our make () = node::number (" ++ value ++ ")
our build () = node::inject make
our walk (n: node) =
    case n:
        node::number x -> node::number x
        node::inject f -> " ++ body ++ "
catch walk (build()):
    ask::get(), k -> k 41
    log::get(), k -> k 52
"
          let types := "make: () -> " ++ rowPrefix actual ++ "node\nbuild: () -> node\nwalk: node -> " ++
            rowPrefix (if invoke then keys else []) ++ "node\n"
          let result := if !invoke then 3 else if request == 0 then 12 else if request == 1 then 41 else 52
          IO.FS.writeFile path src
          for (cmd, flag, out) in [("check", "--types", types),
              ("run", "--print-roots", s!"run roots [node::number {result}]\n")] do
            let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
            unless (if ok then got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty
                else got.exitCode != 0 && got.stderr.contains "InconsistentTypes") do
              throw (IO.userError s!"{src}{cmd}, expected {ok} {out}, got {got.stdout}{got.stderr}")
          IO.println s!"\"{row keys}\",{request},{invoke},{ok}"
