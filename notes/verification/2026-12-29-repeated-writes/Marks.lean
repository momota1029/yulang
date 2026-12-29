import Yulang.DeferredRegisters

/-! A positive cache for the first-write log. A missing mark always
    consults the log. No mark is inherited by a new, empty generation. -/
open Yulang.DeferredRegisters
open Fresh Fresh.ScriptHandler Yulang.ResumerRegisters
namespace LoggedWrites

variable {α : Type}

theorem same_index {i j : Nat} (word : i / 64 = j / 64) (bit : i % 64 = j % 64) :
    i = j := by omega

def Sound (marked : Nat → Bool) (undo : Log α) : Prop :=
  ∀ i, marked i = true → i ∈ undo.map Prod.fst

theorem empty (undo : Log α) : Sound (fun _ => false) undo := by simp [Sound]

theorem hit {marked : Nat → Bool} {undo : Log α} (ok : Sound marked undo)
    (w : Span) (cells : Cells α) (i : Nat) (known : marked i = true) :
    record w ⟨cells, .sparse undo⟩ i = .sparse undo := by
  simp [record, ok i known]

theorem mark {marked : Nat → Bool} {undo : Log α} (ok : Sound marked undo)
    (w : Span) (cells : Cells α) (i : Nat) (inside : w.owns i = true) :
    ∃ log, record w ⟨cells, .sparse undo⟩ i = .sparse log ∧
      Sound (fun j => decide (j = i) || marked j) log := by
  by_cases mem : i ∈ undo.map Prod.fst
  · refine ⟨undo, by simp [record, mem], ?_⟩
    intro j yes
    simp only [Bool.or_eq_true, decide_eq_true_eq] at yes
    rcases yes with rfl | h
    · exact mem
    · exact ok _ h
  · refine ⟨(i, cells i) :: undo, by simp [record, inside, mem], ?_⟩
    intro j yes
    simp only [Bool.or_eq_true, decide_eq_true_eq] at yes
    rcases yes with rfl | h
    · simp
    · simp [ok _ h]

theorem keep_younger {marked : Nat → Bool} {younger : Log α} (older : Log α)
    (ok : Sound marked younger) : Sound marked (rewind older younger) := by
  intro i yes
  rw [rewind, List.map_append, List.mem_append]
  by_cases mem : i ∈ older.map Prod.fst
  · exact .inl mem
  · obtain ⟨p, old, eq⟩ := List.mem_map.mp (ok i yes)
    exact .inr (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨old, by simp [eq, mem]⟩, eq⟩)

#print axioms same_index
#print axioms empty
#print axioms hit
#print axioms mark
#print axioms keep_younger
end LoggedWrites
