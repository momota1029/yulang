import Yulang.NominalRequirements

/-! Compare constraint projection against both CLI entry points.
The layout of node and other is deliberately identical. -/
open Yulang Yulang.UnifiedInference.QualifiedExecution.NominalRequirements

private def nameOf (k : Nat) := if k == 0 then "node" else "other"

private def source (key bound answer : Nat) (written annotated : Bool) : String :=
  let wanted := nameOf bound
  let actual := nameOf answer
  let annotation := if annotated then ": " ++ wanted else ""
  let premise := if written then "Read(key, item=" ++ wanted ++ ")" else "Read key"
  "struct cmd 'k 'v {format:'k}
role Read 'a 'k:
    type item
    our a.read: cmd 'k item -> item
struct node {v:int}
struct other {v:int}
struct key {n:int}
struct leaf {value:int}
our request (): cmd key " ++ nameOf key ++ " = cmd {format:key {n:1}}
our helper(doc:'doc)" ++ annotation ++ " =
    where 'doc: " ++ premise ++ "
    doc.read (request())
impl leaf: Read key:
    type item=" ++ actual ++ "
    our x.read _ = " ++ actual ++ " {v:x.value}
helper (leaf {value:10})
"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  let goal : Roles.Goal := ⟨0,[.var 0, .app 2 []]⟩
  IO.println "command,bound,dictionary,written,annotated,accepted"
  IO.FS.withTempDir fun dir => do
    let path := dir / "command.yu"
    for key in [0,1] do
      for bound in [0,1] do
        for answer in [0,1] do
          for (written, annotated) in [(true,true),(true,false),(false,true)] do
            let caps := [(goal,key)] ++ (if written then [(goal,bound)] else [])
              ++ (if annotated then [(goal,bound)] else [])
            let ok := (project [goal] caps).any (fun t => accepts t (fun _ => .app answer []))
            let src := source key bound answer written annotated
            IO.FS.writeFile path src
            let types := "request: () -> cmd(key, " ++ nameOf key ++ ")\nhelper: 'a -> " ++
              nameOf bound ++ " where 'a: Read(key, item = " ++ nameOf bound ++ ")\n"
            let roots := "run roots [" ++ nameOf answer ++ " { v: 10 }]\n"
            for (cmd,flag,out) in [("check","--types",types),("run","--print-roots",roots)] do
              let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
              unless (if ok then got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty
                  else got.exitCode != 0 && (got.stderr.contains "InconsistentTypes" ||
                    (cmd == "run" && got.stderr.contains "is not compatible with required shape"))) do
                throw (IO.userError s!"{src}{cmd}, accepted={ok}, got {got.stdout}{got.stderr}")
            IO.println s!"{key},{bound},{answer},{written},{annotated},{ok}"
