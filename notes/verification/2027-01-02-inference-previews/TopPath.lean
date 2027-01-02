import Std

/-!
The copy from a later-use graph into a non-cell literal retains only
paths ending at a top leaf. Edges here can include product projections
and variant payloads. A preview may fail or stop at any prefix.
-/
namespace Yuami.FuturePreview

variable {Port : Type}

inductive ToTop (edge : Port → Port → Prop) (top : Port → Prop) : Port → Prop where
  | leaf {i} : top i → ToTop edge top i
  | parent {i j} : edge i j → ToTop edge top j → ToTop edge top i

theorem no_path (edge : Port → Port → Prop) (top : Port → Prop)
    (empty : ∀ p, ¬ top p) (i : Port) : ¬ ToTop edge top i := by
  intro path
  induction path with
  | leaf h => exact empty _ h
  | parent _ _ ih => exact ih

/-- A selected marking cannot change any center if each copied mark needs
a path and each stage preserves absence of top. The preservation premise
covers opening schemes and solving, not just the initial annotations. -/
theorem no_copy {State Step : Type} (top : State → Port → Prop)
    (step : State → Step → State) (edges : State → Port → Port → Prop)
    (copy : State → Port → Prop)
    (paths : ∀ s i, copy s i → ToTop (edges s) (top s) i)
    (stable : ∀ s op, (∀ p, ¬ top s p) → ∀ p, ¬ top (step s op) p)
    (ops : List Step) (s : State) (empty : ∀ p, ¬ top s p) :
    ∀ i, ¬ copy (ops.foldl step s) i := by
  induction ops generalizing s with
  | nil => exact fun i h => no_path (edges s) (top s) empty i (paths s i h)
  | cons op ops ih => exact ih (step s op) (stable s op empty)

#print axioms no_path
#print axioms no_copy
end Yuami.FuturePreview
