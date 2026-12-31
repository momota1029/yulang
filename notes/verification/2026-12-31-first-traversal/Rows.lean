import Std

/-!
A layout records all the constructors with ordered fields. Finite field lists
are represented by pairs terminated by an empty product. Record labels and
the choice between a tuple and a list live in the shared layout. Each leaf
holds one integer. The decoder consumes only the front of its input.

This checks the mathematical order of the fields and the boundary between
adjacent rows. It does not verify SSA lowering, native code or the Rust
implementation of the constructors.
-/
namespace Yulang.IntegerRows

inductive Header where
  | tuple
  | list
  | record (keys : List String)

inductive Layout where
  | integer
  | empty (tag : Header)
  | fields (head rest : Layout)

def Value : Layout → Type
  | .integer => Int64
  | .empty _ => Unit
  | .fields a b => Value a × Value b

def width : Layout → Nat
  | .integer => 1
  | .empty _ => 0
  | .fields a b => width a + width b

def flatten : (s : Layout) → Value s → List Int64
  | .integer, x => [x]
  | .empty _, _ => []
  | .fields a b, x => flatten a x.1 ++ flatten b x.2

def readRow : (s : Layout) → List Int64 → Option (Value s × List Int64)
  | .integer, [] => none
  | .integer, x :: xs => some (x, xs)
  | .empty _, xs => some ((), xs)
  | .fields a b, xs => do
      let (head, mid) ← readRow a xs
      let (rest, tail) ← readRow b mid
      pure ((head, rest), tail)

theorem length (s : Layout) (v : Value s) : (flatten s v).length = width s := by
  induction s with
  | integer => rfl
  | empty => rfl
  | fields a b left right => simp [flatten, width, left, right]

theorem roundtrip (s : Layout) (v : Value s) (suffix : List Int64) :
    readRow s (flatten s v ++ suffix) = some (v, suffix) := by
  induction s generalizing suffix with
  | integer => rfl
  | empty => rfl
  | fields a b left right =>
    simp [flatten, readRow, List.append_assoc, left, right]
    rfl

#print axioms length
#print axioms roundtrip

end Yulang.IntegerRows
