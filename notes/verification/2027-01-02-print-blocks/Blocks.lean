import Yulang.ScriptBatches

/- The cut predicate deliberately ignores guard equality, literal sources,
   public cells and casts. Any of these can prevent a batch, but none can
   allow one to cross a non-consecutive destination. -/
namespace SelectionBlocks
open Yulang.ScriptBatches

abbrev Tape := Nat → Option (Bool × Nat)

def Joins (ops : Tape) (cut : Nat) : Prop :=
  ∃ k i, ops (cut - 1) = some (k, i) ∧ ops cut = some (k, i + 1)

def Run (ops : Tape) (base count : Nat) : Prop :=
  ∃ k dst, ∀ j, j < count → ops (base + j) = some (k, dst + j)

theorem internal (ops : Tape) {base count cut : Nat}
    (run : Run ops base count) (lo : base < cut) (hi : cut < base + count) :
    Joins ops cut := by
  obtain ⟨k, dst, atIndex⟩ := run
  refine ⟨k, dst + (cut - 1 - base), ?_, ?_⟩
  · simpa only [show base + (cut - 1 - base) = cut - 1 by omega] using
      atIndex (cut - 1 - base) (by omega)
  · simpa only [show base + (cut - base) = cut by omega,
      show dst + (cut - base) = dst + (cut - 1 - base) + 1 by omega] using
      atIndex (cut - base) (by omega)

-- Reaching any position in a batch includes the original entry and suffix.
theorem entire (ops : Tape) {base count low high pc : Nat}
    (run : Run ops base count)
    (left : ¬ Joins ops low) (right : ¬ Joins ops high)
    (inRun : base ≤ pc ∧ pc < base + count)
    (visited : low ≤ pc ∧ pc < high) :
    low ≤ base ∧ base + count ≤ high := by
  constructor
  · exact Nat.le_of_not_gt (fun h => left (internal ops run h (by omega)))
  · exact Nat.le_of_not_gt (fun h => right (internal ops run (by omega) h))

-- A reentrant reader may find the original instructions at this entry.
-- This models the successful guard case, including failed operand reads.
theorem either_entry {S V : Type} (test : S → Option Bool) (write : Nat → V → S → S)
    (first : Nat)
    (stable : ∀ i, first ≤ i → ∀ v s, test (write i v s) = test s)
    (xs : List (Lane S V)) (s : S) (b : Bool) (bit : test s = some b)
    (ready : Bool) :
    (if ready then together write b xs first s else separate test write xs first s)
      = separate test write xs first s := by
  cases ready with
  | false => rfl
  | true => exact select_exact test write first stable xs first s b (Nat.le_refl _) bit

#print axioms entire
#print axioms either_entry
end SelectionBlocks
