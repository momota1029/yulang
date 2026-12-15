import Yulang.RecursiveStream

/-! Execute the code emitted by the same infer as Stream.inferred.
Key zero denotes ticks::ask. Every input path is observed through its
last request, including the payload after the final supplied answer. -/
open Yulang.Directed Yulang.OperationalTyping Yulang.UnifiedInference
open RecursiveExecution (run infer)
open RecursiveExecution.Stream (program decls protocol)
open PartialEvaluation (Result)

private def collect : List Nat → Result 1 Nat Nat .atom → Option (List Nat)
  | _, .pure _ => none
  | answers, .request mark payload resume => do
    guard (mark = raw 0)
    match answers with
    | [] => return [payload]
    | a :: rest => return payload :: (← collect rest (resume a))

private def observe (start : Nat) (answers : List Nat) : Option (List Nat) := do
  let some ⟨.atom, code, _⟩ := infer (α := Empty) decls protocol [] [] (program 0 start) | none
  collect answers (run (answers.length + 2) Env.nil code)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (v :: replies) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "expected a seed and zero or more answers")
    let some values := observe v replies
      | throw (IO.userError "unexpected request, layout, value or cut")
    IO.println (String.intercalate " " (values.map toString))
