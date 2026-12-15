import Yulang.FieldInference

/-! Executable side of field_rows.py. The CLI reports the latent row
of a function with a pure unit argument. Generate the corresponding
strict body with the effect keys in declaration order and check its
inferred scheme, including each strict subset of the printed singleton.
A residual constraint is unknown, never success. -/
open Yulang Yulang.OperationalTyping Yulang.Directed Yulang.UnifiedInference
open Yulang.UnifiedInference.FieldInference

private def callbacks : List Nat → Term 1 Nat Nat
  | [] => .lit 0
  | [key] => .lam .atom (.request key (.lit 0))
  | key :: keys => .pair (.lam .atom (.request key (.lit 0))) (callbacks keys)

private def wrap (i : Nat) (t : Term 1 Nat Nat) : Term 1 Nat Nat :=
  match i with
  | 0 => t
  | j + 1 => .record (j + 1) (wrap j t)

private def get (i : Nat) (t : Term 1 Nat Nat) : Term 1 Nat Nat :=
  match i with
  | 0 => t
  | j + 1 => get j (.field t 0)

private def check (count depth slot key : Nat) : String :=
  let δ : Decls 1 Nat Nat := {
    fields := fun id => some (if id = 0 then List.range count else [0])
    lookup := fun _ => none
  }
  let init := wrap depth (.record 0 (callbacks (List.range count)))
  let body := Term.app (.field (get depth (.var 0)) slot) (.lit 0)
  match FieldInference.infer (α := Empty) δ [] [] (.bind init (.last body)) with
  | none => "elaboration-error"
  | some result =>
    let accepts := fun row => checkInstance result.scheme Empty.elim (.base .unit, row)
    if result.layout != .atom then "wrong-layout"
    else if (eval Env.nil result.code |> fun tree => match tree with
      | .request mark _ _ => mark.key != key
      | _ => true) then "wrong-request"
    else match accepts [raw key], accepts [], accepts [raw (key + 1)] with
      | some true, some false, some false => "agree"
      | none, _, _ | _, none, _ | _, _, none => "unknown"
      | _, _, _ => "wrong-scheme"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").mapM String.toNat? with
    | some [count, depth, slot, key] => IO.println (check count depth slot key)
    | _ => throw (IO.userError "expected width, depth, selected slot and inferred operation")
