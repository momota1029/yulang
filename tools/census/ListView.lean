import Yulang.ListView

/-! Compare the complete binary tree computed by §6 with a recursive
Yulang case. Keep the parentheses to detect an incorrect split even when
the leaf order is unchanged. Vary the calls and the list construction. -/
open Yulang.UnifiedInference.QualifiedExecution.ListView

private def label (i : Nat) : String := "x" ++ toString i

private def literal (indices : List Nat) : String :=
  "[" ++ String.intercalate ", " (indices.map fun i => reprStr (label i)) ++ "]"

private def program (first second input : String) : String :=
  "our trace (xs:list str): [] str =
    case std::data::list::view_raw xs:
        std::data::list::list_view::empty -> \"[]\"
        std::data::list::list_view::leaf x -> x
        std::data::list::list_view::node(l,r) -> \"(\" + trace " ++ first ++
    " + \",\" + trace " ++ second ++ " + \")\"\ntrace (" ++ input ++ ")\n"

def main (args : List String) : IO Unit := do
  let (cli,limit) ← match args with
    | [cli] => pure (cli,16)
    | [cli,n] =>
      let some limit := n.toNat? | throw (IO.userError "expected a natural number")
      pure (cli,limit)
    | _ => throw (IO.userError "expected CLI path and optional maximum length")
  IO.println "length,input,calls,trace"
  for n in [:limit+1] do
    let indices := List.range' 7 n
    let joined := literal (indices.take 1) ++ " + " ++ literal (indices.drop 1)
    for (kind,input) in [("literal",literal indices),("joined",joined)] do
      for (first,second) in [("l","r"),("r","l")] do
        let expected := fold "[]" label (fun l r =>
          let (a,b) := if first == "l" then (l,r) else (r,l)
          "(" ++ a ++ "," ++ b ++ ")") 7 n
        let src := program first second input
        let got ← IO.Process.output {cmd := cli, args := #["run","--print-roots","-e",src]}
        let out := "run roots [" ++ reprStr expected ++ "]\n"
        unless got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty do
          throw (IO.userError s!"{src}expected {out}got {got.stdout}{got.stderr}")
        IO.println s!"{n},{kind},{first}{second},\"{expected}\""
