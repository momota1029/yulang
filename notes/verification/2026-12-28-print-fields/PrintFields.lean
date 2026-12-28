import Yulang.ScriptBatches
import Yulang.NestedColumns

/-! Indexed string fields and integer columns. The host has accepted
the request. The fast parser either agrees fully, including a definite
rejection, or yields to the original parser at the current field. -/
namespace PrintFields
open Yulang.ScriptBatches Yulang.NestedColumns

variable {A : Type} (parse : A → Option Int) (fast : A → Option (Option Int64))

def words (acc : List Int64) : List A → Option (List Int)
  | [] => some (acc.map Int64.toInt)
  | x :: xs =>
    match fast x with
    | some (some n) => words (acc ++ [n]) xs
    | some none => none
    | none => readFields parse (acc.map Int64.toInt) (x :: xs)

theorem words_exact (agrees : ∀ x v, fast x = some v → v.map Int64.toInt = parse x)
    (acc : List Int64) (xs : List A) :
    words parse fast acc xs = readFields parse (acc.map Int64.toInt) xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      rw [words]
      cases h : fast x with
      | none => rfl
      | some v =>
          have eq := (agrees x v h).symm
          cases v with
          | none => simp [readFields, eq]
          | some n =>
              simp only [ih, List.map_append, List.map_cons, List.map_nil]
              rw [readFields, eq]
              rfl

theorem batch (agrees : ∀ x v, fast x = some v → v.map Int64.toInt = parse x)
    (xs : List A) :
    (words parse fast [] xs).getD [] = (xs.mapM parse).getD [] := by
  rw [words_exact parse fast agrees, readFields_exact]
  simp

/-- Every span can be read in the concatenation, even if there are
empty fields before or after it. -/
theorem one_field (header tail : List (List UInt8)) (field : List UInt8) :
    let source := header ++ [field] ++ tail
    let span := descend (sizes source) header.length 1
    window span.1 span.2 source.flatten = field := by
  simpa only [List.length_singleton, List.flatten_singleton] using segment header [field] tail

/-- The caller's header and the printed tail are distinct from the
program arguments of a separate document job. -/
theorem metric (render : Int → List UInt8)
    (header : List (List UInt8)) (prior rest : List Int) (n : Int) :
    let source := header ++ (prior ++ [n] ++ rest).map render
    let span := descend (sizes source) (header.length + prior.length) 1
    window span.1 span.2 source.flatten = render n := by
  simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.length_append, List.length_map] using
    one_field (header ++ prior.map render) (rest.map render) (render n)

#print axioms words_exact
#print axioms batch
#print axioms one_field
#print axioms metric
end PrintFields

namespace PrintFields
open Yulang.NestedColumns

variable {A : Type}

theorem roundtrip (render : Int32 → A) (parse : A → Option Int)
    (agrees : ∀ n, parse (render n) = some n.toInt) (xs : List Int32) :
    (xs.map render).mapM parse = some (xs.map Int32.toInt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, agrees, ih]

/-- A contiguous visible window wholly within the decimal suffix.
No statement about raw text or a view crossing the header follows. -/
theorem printed_window (render : Int32 → A) (parse : A → Option Int)
    (agrees : ∀ n, parse (render n) = some n.toInt)
    (header : List A) (prior visible rest : List Int32) :
    let source := header ++ (prior ++ visible ++ rest).map render
    let items := window (header.length + prior.length) visible.length source
    items.mapM parse = some (visible.map Int32.toInt) := by
  have pick := middle (header ++ prior.map render) (visible.map render) (rest.map render)
  simp only [List.length_append, List.length_map, List.append_assoc] at pick
  simp only [List.map_append, List.append_assoc, pick, roundtrip render parse agrees]

#print axioms roundtrip
#print axioms printed_window
end PrintFields
