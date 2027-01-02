/- Append after BitStore.lean and TextGuard.lean with Yulang.JumpOperand imported.
   The byte array denotes the decoded payload, including its exact length.
   The Rust packing, borrow tracking and instruction decoder are assumptions. -/
namespace InlineText

inductive Op where
  | capture (i : Nat)
  | push (literal : String)
  | textEq | ret | other

theorem bytes_exact (s literal : String) :
    some (decide (s.toUTF8 = literal.toUTF8)) =
      TextGuard.reference (.text s) (.text literal) := by
  rw [← TextGuard.compare]
  simp [TextGuard.direct, String.toByteArray_inj]

-- Only an untagged text in the current register file gives a hit.
-- Keep the original evaluator for every other input or body.
variable (read : Nat → Option String) (slow : List Op → Option Bool)

def reference (body : List Op) : Option Bool :=
  match body with
  | [.capture i, .push literal, .textEq, .ret] =>
    match read i with
    | some s => TextGuard.reference (.text s) (.text literal)
    | none => slow body
  | _ => slow body

def prepared (now : List Op) (borrowed : Bool) (i : Nat) (bytes : ByteArray) : Option Bool :=
  if borrowed then reference read slow now
  else match read i with
    | some s => some (decide (s.toUTF8 = bytes))
    | none => reference read slow now

-- The old code supplies the checked register number and bytes. A mutable
-- borrow permits arbitrary replacement. Ordinary text edits touch only
-- two-instruction inputs, so they cannot affect this four-instruction body.
theorem prepared_exact (old now : List Op) (borrowed : Bool)
    (i : Nat) (literal : String) (bytes : ByteArray)
    (shape : old = [.capture i, .push literal, .textEq, .ret])
    (payload : bytes = literal.toUTF8)
    (clean : borrowed = false → old.length = 4 → now = old) :
    prepared read slow now borrowed i bytes = reference read slow now := by
  cases borrowed with
  | true => rfl
  | false =>
    rw [clean rfl (by rw [shape]; rfl), shape, payload]
    cases h : read i with
    | none => simp [prepared, h]
    | some s => simpa [prepared, reference, h] using bytes_exact s literal

#print axioms bytes_exact
#print axioms prepared_exact
end InlineText
