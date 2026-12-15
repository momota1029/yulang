import Yulang.FileDiscovery

/-! Compare file discovery to the CLI over both layouts at two depths.
Use a symlink to make the active root reachable again. The unreachable
file is deliberately ill-formed. Run on a host with POSIX ln. -/
open Yulang.UnifiedInference.QualifiedExecution.Files.Discovery

private def candidates (mode id : Nat) : List Nat :=
  match mode with
  | 0 => []
  | 1 => [id]
  | 2 => [id + 1]
  | _ => [id, id + 1]

private def install (dir : System.FilePath) (name : String) (mode : Nat) (src : String) : IO Unit := do
  IO.FS.createDirAll (dir / name)
  if mode == 1 || mode == 3 then IO.FS.writeFile (dir / (name ++ ".yu")) src
  if mode == 2 || mode == 3 then IO.FS.writeFile (dir / name / "mod.yu") src

private def compare (cli : String) (sugar : Bool) (outer inner : Nat) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let first := candidates outer 1
    let second := if inner == 4 then [0] else candidates inner 3
    let imports := fun (file : Nat) => match file with
      | 0 => [first]
      | 1 | 2 => [second]
      | 5 => [[]]
      | _ => []
    let loaded := load imports (0 :: first ++ second ++ [5]) 0
    let entry := dir / "entry.yu"
    let stmt := if sugar then "use mod math::" else "mod math;\nuse math::"
    IO.FS.writeFile entry (stmt ++ "{x as answer, y}\nanswer+y\n")
    IO.FS.writeFile (dir / "unused.yu") "mod missing;\n"
    install dir "math" outer "mod leaf;\npub x=leaf::n\npub y=2\n"
    if inner == 4 then
      let _ ← IO.Process.run {cmd := "ln", args := #["-s", "../entry.yu", (dir / "math/leaf.yu").toString]}
    else
      install (dir / "math") "leaf" inner "pub n=40\n"
    let got ← IO.Process.output {cmd := cli, args := #["run", "--print-roots", entry.toString]}
    let mode := if first.length == 1 then inner else outer
    let kind := match mode with
      | 0 => "Missing"
      | 3 => "Conflict"
      | 4 => "Cycle"
      | _ => "ok"
    let matched := match loaded with
      | some files => kind == "ok" && files == 0 :: first ++ second &&
          got.exitCode == 0 && got.stdout == "run roots [42]\n"
      | none => kind != "ok" && got.exitCode != 0 && got.stderr.contains ("ModuleLoad(" ++ kind ++ "(")
    unless matched do
      throw <| IO.userError s!"{sugar} {outer} {inner} {loaded} {got.stdout} {got.stderr}"
    IO.println s!"{sugar},{outer},{inner},{kind}"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw <| IO.userError "expected yulang binary"
  IO.println "use_mod,outer,inner,result"
  for sugar in [false,true] do
    for outer in [:4] do
      for inner in [:5] do
        compare cli sugar outer inner

-- A shared dependency is visited once. A missing manifest entry and
-- a cycle wholly below the entry both invalidate the same graph.
private def diamond (last : List (List Nat)) : Nat → List (List Nat)
  | 0 => [[1], [2]]
  | 1 | 2 => [[3]]
  | 3 => last
  | _ => [[]]

#guard load (diamond []) [0,1,2,3,3,4] 0 == some [0,2,1,3]
#guard load (diamond []) [0,1,2,4] 0 == none
#guard load (diamond [[1]]) [0,1,2,3,4] 0 == none
