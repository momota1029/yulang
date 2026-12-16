import Yulang.OperatorChains

/-! Exercise both sides of every infix position with independent whitespace.
The standard + and * use ranks 0/1 and 2/3. Prefix - has rank 4. -/
open Yulang.UnifiedInference.QualifiedExecution.OperatorChains

private inductive Value where
  | val (n : Int)
  | binary (f : Int → Int → Int)
  | unary (f : Int → Int)
  | invalid

private def applyValue : Value → Value → Value
  | .binary f, .val n => .unary (f n)
  | .unary f, .val n => .val (f n)
  | _, _ => .invalid

private def trial (sign : Option Bool) (mask : Nat) : IO (String × String) := do
  let mut src := match sign with
    | none => "2"
    | some true => "-2"
    | some false => "- 2"
  let first := (sign.toList.map fun t => (⟨.unary Neg.neg, t, 4⟩ : Unary Value), Value.val 2)
  let mut steps : Array (Op Value × Operand Value) := #[]
  for i in [:3] do
    let mul := mask.testBit (3*i)
    let l := mask.testBit (3*i+1)
    let r := mask.testBit (3*i+2)
    let bp := if mul then 2 else 0
    let sym := if mul then "*" else "+"
    let f := if mul then Value.binary (· * ·) else Value.binary (· + ·)
    let v := 3 + i
    src := src ++ (if l then " " else "") ++ sym ++ (if r then " " else "") ++ toString v
    steps := steps.push (⟨f, !l && !r, bp, bp + 1⟩, [], .val v)
  let .val n := parseWith applyValue first steps.toList
    | throw <| IO.userError s!"incomplete application in {src}"
  return (src, toString n)

def main (args : List String) : IO Unit := do
  let [cli] := args | throw <| IO.userError "expected CLI path"
  IO.println "expression,root"
  IO.FS.withTempDir fun dir => do
    let file := dir / "ops.yu"
    for sign in [none, some false, some true] do
      for batch in [:16] do
        let cases ← (List.range 32).mapM fun i => trial sign (batch*32+i)
        let src := String.intercalate "; " (cases.map Prod.fst)
        let expected := "run roots [" ++ String.intercalate ", " (cases.map Prod.snd) ++ "]\n"
        IO.FS.writeFile file src
        let got ← IO.Process.output {cmd := cli, args := #["run", "--print-roots", file.toString]}
        unless got.exitCode == 0 && got.stdout == expected && got.stderr.isEmpty do
          throw <| IO.userError s!"{src}\nexpected {expected}got {got.stdout}{got.stderr}"
        for (expr, root) in cases do IO.println s!"{expr},{root}"
