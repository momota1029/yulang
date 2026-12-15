import Yulang.DictionaryParameters

/-! Compare the parameter order computed by the core with both public
type inference and actual dictionary selection. Field order is reversed. -/
open Yulang.UnifiedInference.DictionaryParameters (Command)

private def compareCommand (cli : String) (path : System.FilePath)
    (w : Command) (lists : Bool) : IO Unit := do
  let packed := w.pack (.var 0) (.var 1)
  let .app _ terms := packed | throw (IO.userError "missing head")
  let some (.var 0) := w.key packed | throw (IO.userError "key mismatch")
  let key := terms.map fun t => match t with | .var 0 => true | _ => false
  let slots := key.zipIdx
  let params := slots.map fun (_,i) => s!"'v{i}"
  let fields := slots.reverse.map fun (k,i) =>
    s!"f{i}:" ++ (if lists && !k then "list " else "") ++ s!"'v{i}"
  let signature := key.map fun k => if k then "'key" else "repr"
  let types := key.map fun k => if k == key.head! then "'b" else "'c"
  let (a,b) := if key.head! then ("'b","'c") else ("'c","'b")
  let decl := "struct backend { label:str }\nstruct command " ++ String.intercalate " " params ++
    " { " ++ String.intercalate ", " fields ++ " }\nrole Render 'backend 'key:\n" ++
    "    type repr\n    our backend.render: command " ++ String.intercalate " " signature ++
    " -> repr\nimpl Render backend bool:\n    type repr = str\n    our b.render req = b.label\n" ++
    "impl Render backend int:\n    type repr = bool\n    our b.render req = true\n" ++
    "our run b req = b.render req\nmy b = backend {label:\"yes\"}\n"
  let call := fun (input answer : String) =>
    let vals := slots.map fun (k,i) =>
      s!"f{i}:" ++ (if k then input else if lists then "[" ++ answer ++ "]" else answer)
    "run b (command {" ++ String.intercalate ", " vals ++ "})\n"
  let src := decl ++ call "true" "\"x\"" ++ call "1" "false"
  let ty := "run: 'a -> command(" ++ String.intercalate ", " types ++ ") -> " ++
    b ++ " where 'a: Render(" ++ a ++ ", repr = " ++ b ++ ")\n"
  IO.FS.writeFile path src
  for (cmd, flag, output) in [("check","--types",ty),
      ("run","--print-roots","run roots [\"yes\", true]\n")] do
    let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
    unless got.exitCode == 0 && got.stdout == output && got.stderr.isEmpty do
      throw (IO.userError s!"{src}{cmd}: expected {output}, got {got.stdout}{got.stderr}")
  IO.FS.writeFile path (decl ++ call "true" "false")
  let bad ← IO.Process.output {cmd := cli, args := #["check","--types",path.toString]}
  unless bad.exitCode != 0 && bad.stderr.contains "InconsistentTypes" do
    throw (IO.userError s!"invalid argument accepted or wrong error: {bad.stdout}{bad.stderr}")
  IO.println s!"{key.length},{w.before},{lists},{a},{b}"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a release CLI path")
  IO.println "arity,key_index,list,key_var,repr_var"
  IO.FS.withTempDir fun dir => do
    for size in [2,3,4,5] do
      for i in List.range size do
        for lists in [true,false] do
          compareCommand cli (dir / "command.yu") ⟨1,i,size-i-1⟩ lists
