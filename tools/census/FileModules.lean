import Yulang.LexicalFiles
import Yulang.QualifiedCall

/-! Enumerate all presence masks for sibling and same-stem locations.
Give each candidate its own value. The innermost file uses a private
initializer and shadows its public name with another private binding. -/
open Yulang FileSearch UnifiedInference QualifiedExecution
open RecursiveExecution.Stream (protocol)
open System (FilePath)

private abbrev Module := File (FileModules.Body 1 Nat Nat)

private def valueFile (n : Nat) : Module :=
  ⟨n, fun _ => none, [⟨1, false, .lit n⟩, ⟨2, true, .var 1⟩, ⟨2, false, .lit 90⟩]⟩

private def observe : (s : OperationalTyping.Shape) → PartialEvaluation.Result 1 Nat Nat s → Option Nat
  | .atom, .pure (some v) => some v
  | _, _ => none

private def expect (disk : Disk (FileModules.Body 1 Nat Nat)) (entry : Path) (file : Module)
    (names : List String) (client : FieldInference.Term 1 Nat Nat := .var 2) : IO (Option Nat) := do
  let some out := LexicalFiles.infer disk entry file names client Call.db protocol [] [] []
    | return none
  let some v := QualifiedExecution.run Call.db [] out (Call.caller false) OperationalTyping.Env.nil 1
    | throw (IO.userError "accepted a module query without an execution result")
  let some value := observe _ v
    | throw (IO.userError "accepted a module query without a scalar value")
  return some value

private def address (dir : FilePath) (p : Path) :=
  p.dir.foldl (· / ·) dir / (p.stem ++ ".yu")

private def save (path : FilePath) (text : String) : IO Unit := do
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text

private def trial (cli : String) (dir : FilePath) (nested loaded : Bool) (mask : Nat) : IO Unit := do
  let client : Path := ⟨[], "client"⟩
  let parent : Path := if nested then ⟨["bag"], "mod"⟩ else ⟨[], "bag"⟩
  -- Include the two forbidden mod/mod/... decoys in the directory-entry case.
  let paths : List Path := [⟨parent.dir, "part"⟩, ⟨parent.dir ++ ["part"], "mod"⟩,
    ⟨parent.dir ++ [parent.stem], "part"⟩, ⟨parent.dir ++ [parent.stem,"part"], "mod"⟩]
  let leaves := paths.zipIdx.filter fun pair => mask.testBit pair.2
  for (path,i) in leaves do
    save (address dir path) s!"my hidden={10+i}\npub value=hidden\nmy value=90\n"
  let outer : Module := ⟨0, fun name => if name == "bag" then some false else none, []⟩
  let inner : Module := ⟨1, fun name => if name == "part" then some true else none, []⟩
  let disk := fun p => if p == parent then some inner else
    (leaves.find? fun x => x.1 == p).map (fun x => valueFile (10+x.2))
  let file := if loaded then client else parent
  let names := if loaded then ["bag","part"] else ["part"]
  let result ← expect disk file (if loaded then outer else inner) names
  save (address dir parent) ("pub mod part;\n" ++ if loaded then "" else "part::value\n")
  if loaded then save (address dir client) "mod bag;\nbag::part::value\n"
  let ty := String.intercalate "::" (names ++ ["value"]) ++ ": int\n"
  for (cmd,flag) in [("check","--types"),("run","--print-roots")] do
    let got ← IO.Process.output {cmd := cli, args := #[cmd, flag, (address dir file).toString]}
    let ok := match result with
      | some v => got.exitCode == 0 && got.stderr.isEmpty &&
          got.stdout == (if cmd == "check" then ty else s!"run roots [{v}]\n")
      | none =>
        let relevant := if nested then mask % 4 else mask
        got.exitCode == 1 && got.stdout.isEmpty &&
          got.stderr.contains (if relevant == 0 then "ModuleLoad(Missing" else "ModuleLoad(Conflict")
    unless ok do
      throw (IO.userError s!"{nested}/{loaded}/{mask} {result} {cmd} {got.stdout}{got.stderr}")
  IO.println s!"{nested},{loaded},{mask},{result.map toString |>.getD "rejected"}"

/-- Vary every subset of ancestors which bind x. Each also pushes a
private slot, so lexical distance alone cannot encode the de Bruijn index.
An absent x should fail in the initializer, even with the later shadow. -/
private def lexical (cli : String) (dir : FilePath) (depth mask mode : Nat) : IO Unit := do
  let names := (List.range depth).map fun i => s!"m{i}"
  let key := if mode == 1 then 1 else 2
  let label := if mode == 1 then "x" else "result"
  let query := String.intercalate "::" (names ++ [label])
  let call := mode >= 4
  let useSite := if call then query ++ " 75" else query
  let entry : Path := ⟨[], "start"⟩
  let mut files : List (Path × Module) := []
  for i in [:depth] do
    let path : Path := ⟨[], if i == 0 then "start" else s!"m{i-1}"⟩
    let child := s!"m{i}"
    let pub := i != 0
    let binds := mask.testBit i
    let value := 17+i
    let extra := if mode == 2 && i == 0 then "pub result=70\n" else ""
    let vals : FileModules.Body 1 Nat Nat :=
      (if extra.isEmpty then [] else [⟨2,true,.lit 70⟩]) ++
      (if binds then [⟨1,false,.lit value⟩] else []) ++ [⟨3,false,.lit 80⟩]
    let src := extra ++ (if binds then s!"my x={value}\n" else "") ++ "my z=80\n" ++
      (if pub then "pub " else "") ++ s!"mod {child};\n" ++ (if pub then "" else useSite ++ "\n")
    save (address dir path) src
    files := (path, ⟨i, fun k => if k == child then some pub else none, vals⟩) :: files
  let leaf : Path := ⟨[], s!"m{depth-1}"⟩
  let visible := mode != 2
  let duplicate := mode == 3
  let rhs : FieldInference.Term 1 Nat Nat :=
    if call then .lam .atom (.var (if mode == 4 then 2 else 0)) else .var 1
  let vals : FileModules.Body 1 Nat Nat :=
    [⟨key,visible,rhs⟩, ⟨if call then 4 else key,duplicate,.lit 90⟩]
  let arg := if mode == 4 then " arg" else if mode == 5 then " x" else ""
  let shadow := if call then "h" else label
  save (address dir leaf) ((if visible then "pub" else "my") ++ s!" {label}{arg}=x\n" ++
    (if duplicate then "pub" else "my") ++ s!" {shadow}=90\n")
  files := (leaf, ⟨depth, fun _ => none, vals⟩) :: files
  let disk := fun p => files.lookup p
  let some root := disk entry | throw (IO.userError "missing generated root")
  let client : FieldInference.Term 1 Nat Nat :=
    if call then .app (.var key) (.lit 75) else .var key
  let typeText := if mode == 4 then "any -> int" else if mode == 5 then "'a -> 'a" else "int"
  let result ← expect disk entry root names client
  let nearest := ((List.range depth).reverse.find? fun i => mask.testBit i).map (17+·)
  unless result == (if mode == 5 then some 75 else if visible && !duplicate then nearest else none) do
    throw (IO.userError s!"unexpected resolution {depth}/{mask}/{mode}: {result}")
  for (cmd,flag) in [("check","--types"),("run","--print-roots")] do
    let got ← IO.Process.output {cmd := cli, args := #[cmd, flag, (address dir entry).toString]}
    let ok := match result with
      | some v => got.exitCode == 0 && got.stderr.isEmpty &&
          got.stdout == (if cmd == "check" then query ++ ": " ++ typeText ++ "\n" else s!"run roots [{v}]\n")
      | none => got.exitCode == 1 && got.stdout.isEmpty &&
          got.stderr.contains (if duplicate then "Duplicate" else "Unknown")
    unless ok do
      throw (IO.userError s!"{depth}/{mask}/{mode} {result} {cmd} {got.stdout}{got.stderr}")
  IO.println s!"{depth},{mask},{mode},{result.map toString |>.getD "rejected"}"

def main (args : List String) : IO Unit := do
  if let [cli, "--lexical"] := args then
    IO.println "depth,bindings,mode,root"
    for depth in [1:6] do
      for mask in [:2^depth] do
        for mode in [:6] do
          IO.FS.withTempDir fun dir => lexical cli dir depth mask mode
    return
  let [cli] := args | throw (IO.userError "expected the CLI path")
  IO.println "directory_entry,imported,mask,root"
  for nested in [false,true] do
    for loaded in [false,true] do
      for mask in List.range 16 do
        IO.FS.withTempDir fun dir => trial cli dir nested loaded mask
