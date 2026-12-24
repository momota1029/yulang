import Std

/-! Pure record operations after splitting text into physical lines.
    Tokenization, header syntax and the runtime representations are
    outside the model. Score lines are consumed by width alone. -/
namespace Yulang.FastqRecords

-- A private byte scan has the same acceptance condition as testing
-- every byte. Empty physical lines are rejected separately.
def graphicWidth (xs : List Nat) : Int :=
  if xs.all (fun x => decide (33 ≤ x ∧ x ≤ 126)) then xs.length else -1

theorem graphic_iff (xs : List Nat) (n : Nat) :
    graphicWidth xs = n ↔ xs.length = n ∧ ∀ x ∈ xs, 33 ≤ x ∧ x ≤ 126 := by
  simp only [graphicWidth, List.all_eq_true, decide_eq_true_eq]
  split
  · rename_i h
    rw [and_iff_left h]
    omega
  · rename_i h
    simp [h]

theorem score_roundtrip (offset : Nat) (xs : List Nat)
    (valid : ∀ x ∈ xs, offset ≤ x) :
    (xs.map (· - offset)).map (· + offset) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at valid
    simp only [List.map_cons, Nat.sub_add_cancel valid.1, ih valid.2]

variable {α : Type}

def scores (need : Nat) (lines : List (List α)) : Option (List α × List (List α)) :=
  match lines with
  | [] => if need = 0 then some ([], []) else none
  | piece :: rest =>
    if need = 0 then some ([], piece :: rest)
    else if 0 < piece.length ∧ piece.length ≤ need then do
      let (xs, tail) ← scores (need - piece.length) rest
      return (piece ++ xs, tail)
    else none

theorem exact_boundary (pieces rest : List (List α))
    (nonempty : ∀ p ∈ pieces, p ≠ []) :
    scores pieces.flatten.length (pieces ++ rest) = some (pieces.flatten, rest) := by
  induction pieces with
  | nil => cases rest <;> simp [scores]
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at nonempty
    have pos := List.length_pos_iff.mpr nonempty.1
    have nz : p.length + ps.flatten.length ≠ 0 := by omega
    rw [List.flatten_cons, List.length_append, List.cons_append, scores]
    rw [ite_eq_right nz, ite_eq_left ⟨pos, by omega⟩, show p.length + ps.flatten.length - p.length =
      ps.flatten.length by omega, ih nonempty.2]
    rfl

theorem consume_exactly (lines : List (List α)) (need : Nat)
    (xs : List α) (rest : List (List α))
    (h : scores need lines = some (xs, rest)) :
    xs.length = need ∧ xs ++ rest.flatten = lines.flatten := by
  induction lines generalizing need xs rest with
  | nil =>
    rw [scores] at h
    split at h <;> simp_all
  | cons piece tail ih =>
    rw [scores] at h
    split at h
    · simp_all
    split at h
    · cases e : scores (need - piece.length) tail with
      | none => simp [e] at h
      | some v =>
        rcases v with ⟨ys, remaining⟩
        obtain ⟨size, order⟩ := ih _ _ _ e
        simp [e] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [List.length_append, List.flatten_cons, List.append_assoc, order, and_true]
        omega
    · contradiction

end Yulang.FastqRecords
