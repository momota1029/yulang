import Std

/-! Store only the projection needed by later iterations. Completed
    blocks and the partial tail form one ordered sequence. -/
namespace Yulang.TrainingBlocks

variable {A B S : Type}

structure Store (A : Type) where
  saved : List (List A)
  tail : List A

def rows (s : Store A) := s.saved.flatten ++ s.tail

def push (limit : Nat) (s : Store A) (x : A) : Store A :=
  let t := s.tail ++ [x]
  if limit ≤ t.length then ⟨s.saved ++ [t], []⟩ else ⟨s.saved, t⟩

theorem rows_push (limit : Nat) (s : Store A) (x : A) :
    rows (push limit s x) = rows s ++ [x] := by
  simp only [push]
  split <;> simp [rows]

theorem tail_bound (limit : Nat) (pos : 0 < limit) (s : Store A) (x : A) :
    (push limit s x).tail.length < limit := by
  simp only [push]
  split
  · exact pos
  · next h => exact Nat.lt_of_not_ge h

theorem saved_rows (limit : Nat) (project : A → B) (s : Store B) (input : List A) :
    rows (input.foldl (fun t x => push limit t (project x)) s) =
      rows s ++ input.map project := by
  induction input generalizing s with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, rows_push, List.append_assoc,
      List.singleton_append, List.map_cons]

def build (limit : Nat) (project : A → B) (input : List A) :=
  input.foldl (fun t x => push limit t (project x)) (⟨[], []⟩ : Store B)

theorem read_eq (limit : Nat) (project : A → B) (input : List A) (i : Nat) :
    (rows (build limit project input))[i]? = input[i]?.map project := by
  unfold build
  rw [saved_rows]
  simp [rows]

theorem pass_eq (limit : Nat) (project : A → B) (input : List A)
    (step : S → B → S) (seed : S) :
    let s := build limit project input
    s.tail.foldl step (s.saved.foldl (fun acc block => block.foldl step acc) seed) =
      input.foldl (fun acc x => step acc (project x)) seed := by
  have h : rows (build limit project input) = input.map project := by
    unfold build
    rw [saved_rows]
    simp [rows]
  rw [← List.foldl_map, ← h]
  simp [rows, List.foldl_flatten]

end Yulang.TrainingBlocks
