import Std

/-!
An edge points from a binding to a reader of that binding. The initial
step follows a read. Subsequent steps may also revisit another input of a
reader, but cannot cross a position that has already been checked.
-/
namespace Yulang.UnifiedInference.ConstructionReaders

inductive Reach (edge : Nat → Nat → Prop) (i : Nat) : Nat → Prop where
  | first {j} : edge i j → i < j → Reach edge i j
  | forward {j k} : Reach edge i j → edge j k → i < k → Reach edge i k
  | backward {j k} : Reach edge i j → edge k j → i < k → Reach edge i k

/-- It suffices to index later readers in the initial module. Earlier
    queries may have retained any other edges from the full relation.
    A backward step uses the current position as the reader. -/
theorem subsequent_iff {Owner : Type} (owner : Nat → Owner) (i : Nat)
    (full indexed : Nat → Nat → Prop)
    (locality : ∀ s r, full s r → owner s = owner r)
    (sound : ∀ s r, indexed s r → full s r)
    (covered : ∀ s r, full s r → i < r → owner r = owner i → indexed s r)
    (target : Nat) : Reach indexed i target ↔ Reach full i target := by
  constructor
  · intro path
    induction path with
    | first e h => exact .first (sound _ _ e) h
    | forward _ e h ih => exact .forward ih (sound _ _ e) h
    | backward _ e h ih => exact .backward ih (sound _ _ e) h
  · intro path
    suffices i < target ∧ owner target = owner i ∧ Reach indexed i target from this.2.2
    induction path with
    | first e h =>
      have same := (locality _ _ e).symm
      exact ⟨h, same, .first (covered _ _ e h same) h⟩
    | forward _ e h ih =>
      have same := (locality _ _ e).symm.trans ih.2.1
      exact ⟨h, same, .forward ih.2.2 (covered _ _ e h same) h⟩
    | backward _ e h ih =>
      have same := (locality _ _ e).trans ih.2.1
      exact ⟨h, same, .backward ih.2.2 (covered _ _ e ih.1 ih.2.1) h⟩

end Yulang.UnifiedInference.ConstructionReaders
