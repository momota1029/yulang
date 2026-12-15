import Yulang.RecursiveTags
import Yulang.RecursiveStream

/-! Execute the kernel visitor with the inferred identity arm. Compare
the complete order of leaf results for nested, empty and wide nodes. -/
open Yulang.UnifiedInference
open QualifiedExecution RecursiveTags
open RecursiveExecution.Stream (decls protocol)
open DictionaryParameters

private def family : StoredArrows.Family 1 Nat Unit :=
  ⟨fun _ => .atom, fun _ => .base .int⟩

private def leafArm : Option (StoredArrows.Arm family [] Empty Nat .atom ()) := do
  let src : RecursiveExecution.Program 1 Nat Nat := .finish (.last (.var 0))
  let out ← RecursiveExecution.infer decls ((liftProtocol protocol).rename some)
    [.atom] (RecursiveExecution.inside (context [] [])) src
  if h : out.layout.shape = .atom then return ⟨src, out, h⟩
  else none

private abbrev Input := Tree (StoredArrows.Value family Nat)

private def block (xs : List Nat) : Input := .block (xs.map fun i => ⟨(),i⟩)

private def render : Input → String
  | .branch l r => "node::paragraph [" ++ render l ++ ", " ++ render r ++ "]"
  | .block xs => "node::paragraph [" ++
    String.intercalate ", " (xs.map fun x => "node::text " ++ toString (show Nat from x.2)) ++ "]"

private def leaves : Tree Nat → List Nat
  | .block xs => xs
  | .branch l r => leaves l ++ leaves r

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  let some arm := leafArm | throw (IO.userError "leaf inference failed")
  let header := "enum node:
    text int
    paragraph (list node)
our read (n:node): [] list int =
    case n:
        node::text i -> [i]
        node::paragraph xs -> collect xs
our collect (xs:list node): [] list int =
    case xs:
        [a, ..inner, z] -> read a + collect inner + read z
        [x] -> read x
        [] -> []
"
  IO.println "width,shape,leaves"
  IO.FS.withTempDir fun dir => do
    let path := dir / "recursive.yu"
    for n in List.range 9 do
      let input := block (List.range n)
      let endParts := Tree.branch (block [11]) (block [22,33])
      for (name,tree) in [("block",input),("left",.branch input endParts),
          ("right",.branch endParts input),("empty",.branch (block []) (.branch input (block [])))] do
        let .pure (some output) := visit family [] .nil (fun _ => arm) 1 32 tree
          | throw (IO.userError "visitor did not return")
        let expected := toString (leaves output)
        let src := header ++ "read (" ++ render tree ++ ")\n"
        IO.FS.writeFile path src
        for (cmd, flag, out) in [("check", "--types", "read: node -> list int\ncollect: list (node) -> list int\n"),
            ("run", "--print-roots", s!"run roots [{expected}]\n")] do
          let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
          unless got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty do
            throw (IO.userError s!"{src}{cmd}, expected {out}, got {got.stdout}{got.stderr}")
        IO.println s!"{n},{name},\"{expected}\""
