import Yulang.ReferenceRead
import Yulang.QualifiedCall

/-! Compare first-callback escape and ambient forwarding on every script
of up to three callback invocations. The kernel uses atom 0 as the erased
unit sentinel. This checks execution at the inferred layout, not Instance.
The two public signatures are checked separately against the source row. -/
open Yulang UnifiedInference QualifiedExecution ReferenceRead
open PartialEvaluation (Trace Result done)
open RecursiveExecution.Stream (protocol)

private abbrev Term := FieldInference.Term 1 Nat Nat

private def body (index : Nat) : List Bool → Term
  | [] => .lit 0
  | ask :: rest =>
    let v : Term := .lit (index + 11)
    let arg := if ask then FieldInference.Term.request 7 v else v
    .letE (.app (.var index) arg) (body (index+1) rest)

private def answer : Trace 1 Nat Nat (Option Nat) → Option (Option Nat)
  | .pure v => v
  | .request mark payload resume =>
    if mark = Directed.raw 7 then answer (resume (payload+1)) else none

private def observe : (s : OperationalTyping.Shape) → Result 1 Nat Nat s → Option (Option Nat)
  | .arrow (.arrow .atom .atom) .atom, .pure (some f) =>
    answer (first 8 (f (done (probe 8))))
  | _, _ => none

private def trial (cli : String) (path : System.FilePath) (calls : List Bool) : IO Unit := do
  let term : Term := .lam (.arrow .atom .atom) (body 0 calls)
  let src : Source 1 Nat Nat := ⟨[], .finish (.last term)⟩
  let some out := QualifiedExecution.infer Call.db protocol [] [] src
    | throw (IO.userError "could not infer the layout of run")
  let some r := QualifiedExecution.run Call.db [] out (Call.caller false) OperationalTyping.Env.nil 1
    | throw (IO.userError "no execution result")
  let some expected := observe _ r
    | throw (IO.userError "unexpected cut, request or layout")
  let statements := String.join (calls.zipIdx.map fun (ask,i) =>
    let x := toString (i+11)
    "f " ++ (if ask then "(ask::get " ++ x ++ ")" else x) ++ "; ")
  let source := "pub act ask:\n    pub get: int -> int\npub make (): ref _ int = ref {run: \\f -> { "
    ++ statements ++ "() }}\npub read () = (make()).get()\ncatch read(): ask::get x, k -> k (x+1)\n"
  IO.FS.writeFile path source
  let row := if calls.contains true then "ask" else ""
  let latent := if row.isEmpty then "" else "[ask] "
  let types := "make: () -> ref '[" ++ row ++ "] int\nread: () -> " ++ latent ++ "int\n"
  let check ← IO.Process.output {cmd := cli, args := #["check","--types",path.toString]}
  unless check.exitCode == 0 && check.stderr.isEmpty && check.stdout == types do
    throw (IO.userError s!"{source}{check.stdout}{check.stderr}")
  let got ← IO.Process.output {cmd := cli, args := #["run","--print-roots",path.toString]}
  let ok := match expected with
    | some v => got.exitCode == 0 && got.stderr.isEmpty && got.stdout == s!"run roots [{v}]\n"
    | none => got.exitCode != 0 && got.stdout.isEmpty &&
        got.stderr.trimAscii == "ref.get: run returned without calling the callback".toSlice
  unless ok do throw (IO.userError s!"{source}{expected} vs {got.stdout}{got.stderr}")
  IO.println s!"{statements},{row},{expected.map toString |>.getD "abort"}"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  IO.println "calls,outer,result"
  IO.FS.withTempDir fun dir => do
    for n in [:4] do
      for mask in [:2^n] do
        trial cli (dir / "read.yu") ((List.range n).map mask.testBit)
