import Yulang.WithScope

/-! Vary source order independently of evaluation order. Both the
outer argument and the value captured under the lambda are observed. -/
open Yulang Yulang.UnifiedInference
open OperationalTyping (eval Env)
open QualifiedExecution.WithScope (Binding)

private def entry (exported : Bool) (i : Fin 3) : Binding 1 Nat Nat :=
  match i.val with
  | 0 => ⟨0, exported, .lit 7⟩
  | 1 => ⟨1, false, .lam .atom (.var 1)⟩
  | _ => ⟨2, true, .app (.var 1) (.lit 0)⟩

private def spell (modifier : String) (i : Fin 3) : String :=
  match i.val with
  | 0 => modifier ++ " x = 7"
  | 1 => "my g = \\z -> x"
  | _ => "our y = g 0"

private def orders : List (List (Fin 3)) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

private def expected (order : List (Fin 3)) (exported : Bool) : Option (Nat × Nat) := do
  let ds := order.map (entry exported)
  let indices ← (List.finRange 3).mapM fun i =>
    let j := order.idxOf i
    if h : j < ds.length then some (⟨j,h⟩ : Fin ds.length) else none
  let outer := fun x => if x == 0 then some 0 else none
  let src ← QualifiedExecution.WithScope.lower ds indices outer (.pair (.var 0) (.var 2)) []
  let .finish body := src.body | none
  let decls : FieldInference.Decls 1 Nat Nat := ⟨fun _ => none, fun _ => none⟩
  match FieldInference.infer (α := Empty) decls [] [] (.bind (.lit 42) body) with
  | some ⟨.pair .atom .atom, code, _⟩ =>
    match eval Env.nil code with
    | .pure (a,b) => some (a,b)
    | _ => none
  | _ => none

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a release CLI path")
  IO.println "visibility,source_order,target_x,captured_x"
  IO.FS.withTempDir fun dir => do
    let path := dir / "scope.yu"
    for modifier in ["my","our","pub"] do
      for order in orders do
        let some (a,b) := expected order (modifier != "my") | throw (IO.userError "invalid block")
        let src := "our f (x:int) = (x,y) with:\n    " ++
          String.intercalate "\n    " (order.map (spell modifier)) ++ "\nf 42\n"
        IO.FS.writeFile path src
        for (cmd, flag, output) in [("check","--types","f: int -> (int, int)\n"),
            ("run","--print-roots",s!"run roots [({a}, {b})]\n")] do
          let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
          unless got.exitCode == 0 && got.stdout == output && got.stderr.isEmpty do
            throw (IO.userError s!"{src}{cmd}: expected {output}, got {got.stdout}{got.stderr}")
        let names := String.join (order.map fun i => #["x","g","y"][i.val]!)
        IO.println s!"{modifier},{names},{a},{b}"
