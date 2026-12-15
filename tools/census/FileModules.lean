import Yulang.FileModules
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
    (names : List String) : Option Nat := do
  let some out := FileModules.infer disk entry file names 2 (fun _ => none) Call.db protocol [] [] []
    | none
  let some v := QualifiedExecution.run Call.db [] out (Call.caller false) OperationalTyping.Env.nil 1
    | none
  observe _ v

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
  let result := expect disk file (if loaded then outer else inner) names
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

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected the CLI path")
  IO.println "directory_entry,imported,mask,root"
  for nested in [false,true] do
    for loaded in [false,true] do
      for mask in List.range 16 do
        IO.FS.withTempDir fun dir => trial cli dir nested loaded mask
