import Yulang.RankedFields

/-! Compare the binders in §6's actual projection scheme with source-level
projections, using either a name or the declaration ordinal. The
decision below is specific to returning one argument unchanged or
calling one nullary callback, with no other constraints. -/
open Yulang.UnifiedInference.QualifiedExecution.RankedFields
open Yulang.Inference

private def arg (b : Bool) : Option (Option Unit) :=
  if b then some none else none

private def name (b : Bool) := if b then "'b" else "'a"

private def check (cli : String) (file : System.FilePath) (src : String)
    (expected : Option String) : IO Unit := do
  IO.FS.writeFile file src
  let got ← IO.Process.output {cmd := cli, args := #["run", "--print-roots", file.toString]}
  let ok := match expected with
    | some root => got.exitCode == 0 && got.stdout == "run roots [" ++ root ++ "]\n"
    | none => got.exitCode != 0 && got.stderr.contains "InconsistentTypes"
  unless ok do
    throw <| IO.userError s!"{src}\nexpected {expected}, got {got.stdout}{got.stderr}"

private def declarationSource (positional : Bool) (signature : String) : String :=
  if positional then "struct poly(" ++ signature ++ ")"
  else "struct poly { call:" ++ signature ++ " }"

private def construct (positional : Bool) (body : String) : String :=
  if positional then "poly(" ++ body ++ ")"
  else "poly {call:" ++ body ++ "}"

def main (args : List String) : IO Unit := do
  let (cli, positional) ← match args with
    | [cli] => pure (cli, false)
    | [cli, "--positional"] => pure (cli, true)
    | _ => throw <| IO.userError "expected CLI path and optional --positional"
  let selected := if positional then "p.0" else "p.call"
  IO.println "signature,body,alias,accepted"
  IO.FS.withTempDir fun dir => do
    let file := dir / "field.yu"
    for mask in [:8] do
      let (a,b,c) := (mask.testBit 0, mask.testBit 1, mask.testBit 2)
      let decl : Field Unit := .bind (.bind (.arrow (.pure (.var (arg a)))
        (.pure (.arrow (.var (arg b)) .empty (.var (arg c)) .empty))))
      let .existsSlot (.existsSlot (.and (.tyLe
          (.arrow (.var x) .empty (.arrow (.var y) .empty (.var z) .empty) .empty) _) _)) :=
          fixed (n := 1) (Key := Nat) decl
        | throw <| IO.userError "unexpected field scheme"
      let sig := name a ++ " -> " ++ name b ++ " -> " ++ name c
      for (body,id) in [("x",x),("y",y)] do
        for callee in [selected, "f"] do
          let src := declarationSource positional sig ++ "\nmy k x y=" ++ body ++
            "\nmy p=" ++ construct positional "k" ++ "\nmy f=" ++ selected ++
            "\nmy i:int=" ++ callee ++
            " 1 2\nmy s:str=" ++ callee ++ " \"a\" \"b\"\n(i,s)"
          let root := if body == "x" then "(1, \"a\")" else "(2, \"b\")"
          check cli file src (if id == z then some root else none)
          IO.println s!"{sig},{body},{callee},{id == z}"
    for a in [false,true] do
      for b in [false,true] do
        let decl : Field Unit := .bind (.bind (.arrow
          (.pure (.arrow (.base .unit) .empty (.var (arg false)) (.var (arg a))))
          ⟨.var (arg false), .var (arg b)⟩))
        let .existsSlot (.existsSlot (.and (.tyLe
            (.arrow (.arrow _ _ _ (.var x)) .empty _ (.var y)) _) _)) :=
            fixed (n := 1) (Key := Nat) decl
          | throw <| IO.userError "unexpected callback scheme"
        let sig := "(() -> [" ++ name a ++ "] 'v) -> [" ++ name b ++ "] 'v"
        let src := declarationSource positional sig ++ "\npub mk ()=" ++
          construct positional "\\f -> f()" ++ "\n42"
        check cli file src (if x == y then some "42" else none)
        IO.println s!"{sig},f(),unused,{x == y}"
