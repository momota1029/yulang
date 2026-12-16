import Yulang.FieldInference

/-! Executable side of field_rows.py. The CLI reports the latent row
of a function with a pure unit argument. Generate the corresponding
strict body with the effect keys in declaration order. Positional tests
resolve ordinal selection through the declared nominal layout before
inference; internal labels are not source positions. A residual
constraint is unknown, never success. -/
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

private def ordinal (δ : Decls 1 Nat Nat) (access : PositionAccess) (Γ : List Layout)
    (receiver : Term 1 Nat Nat) (atIndex pastEnd : Nat) : Option (Term 1 Nat Nat) := do
  let read ← resolvePosition δ access Γ receiver atIndex
  -- Bound, visibility, and positional ownership are checked at every
  -- level of the nested construction, not just the innermost struct.
  if read.selection.path.index != atIndex ||
      (resolvePosition δ access Γ receiver pastEnd).isSome ||
      (resolvePosition δ { access with visible := fun _ => false } Γ receiver atIndex).isSome ||
      (resolvePosition δ { access with positional := fun _ => false } Γ receiver atIndex).isSome then
    none
  else
    some (.field receiver read.selection.name)

private def positionalCheck (count depth index key : Nat) (reverse : Bool) : String := Id.run do
  let indices := List.range count
  let labels := indices.map (fun i => i + 10)
  let δ : Decls 1 Nat Nat := {
    fields := fun id => some (if id = 0 then labels else [10])
    lookup := fun _ => none
  }
  let access : PositionAccess := { positional := fun _ => true, visible := fun _ => true }
  let init := wrap depth (.record 0 (callbacks (if reverse then indices.reverse else indices)))
  let some source := elaborate δ [] init | return "construction-error"
  let Γ := [source.layout]
  let mut receiver : Term 1 Nat Nat := .var 0
  for _ in List.range depth do
    let some next := ordinal δ access Γ receiver 0 1 | return "outer-selection-error"
    receiver := next
  let some field := ordinal δ access Γ receiver index count | return "selection-error"
  let body := Term.app field (.lit 0)
  let some result := FieldInference.infer (α := Empty) δ [] [] (.bind init (.last body)) |
    return "elaboration-error"
  if result.layout != .atom then return "wrong-layout"
  match eval Env.nil result.code with
  | .request mark _ _ => if mark.key != key then return "wrong-request"
  | _ => return "wrong-request"
  let accepts := fun row => checkInstance result.scheme Empty.elim (.base .unit, row)
  let rejected := accepts [] :: ((List.range (count + 1)).filter (· != key)).map
    (fun other => accepts [raw other])
  if accepts [raw key] == none || rejected.contains none then return "unknown"
  if accepts [raw key] == some true && rejected.all (· == some false) then
    return "agree"
  return "wrong-scheme"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | "positional" :: numbers =>
      match numbers.mapM String.toNat? with
      | some [count, depth, index, key, reverse] =>
        if reverse > 1 then throw (IO.userError "expected positional order 0 or 1")
        IO.println (positionalCheck count depth index key (reverse == 1))
      | _ => throw (IO.userError "expected positional width, depth, index, operation and order")
    | numbers =>
      match numbers.mapM String.toNat? with
      | some [count, depth, slot, key] => IO.println (check count depth slot key)
      | _ => throw (IO.userError "expected width, depth, selected slot and inferred operation")
