import Yulang.MatchedCalls
import Yulang.MatchedCost

/-!
# A discharged cap answers the original stack query

The table is indexed by caller port. Its edges point from a demand
to a supplier. The stack semantics goes in the other direction.
Only correspondence of individual adjacency rows, not equality of
the transitive closures or of the final answers, is assumed.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.MatchedSolver
open Yulang.MatchedCalls
open Region (Lower)

universe u w
variable {D : Type u} {C : Type w}
    {ordinary : Nat → Nat → Prop} {internal : D → D → Prop}
    {enter : C → Nat → D → Prop} {leave : C → D → Nat → Prop}
    {g : Graph} {seed : Nat → Cap} {r : State}

/-- Empty paths need not be stored as self-edges. -/
def Rows (g : Graph) (ordinary : Nat → Nat → Prop) (internal : D → D → Prop)
    (enter : C → Nat → D → Prop) (leave : C → D → Nat → Prop) : Prop :=
  ∀ x y, x ≠ y → (x ∈ next g y ↔ composed ordinary internal enter leave x y)

theorem reverse_iff (rows : Rows g ordinary internal enter leave) (x y : Nat) :
    Path g y x ↔ PathBounds.Path (composed ordinary internal enter leave) x y := by
  constructor
  · intro p
    induction p with
    | start => exact .nil
    | @step i j earlier edge ih =>
      by_cases same : j = i
      · exact same.symm ▸ ih
      have one : PathBounds.Path (composed ordinary internal enter leave) j i :=
        .snoc .nil ((rows j i same).mp edge)
      clear earlier edge same
      induction ih with
      | nil => exact one
      | snoc _ e prev => exact .snoc prev e
  · intro p
    induction p with
    | nil => exact .start
    | @snoc i j _ e ih =>
      by_cases same : i = j
      · exact same ▸ ih
      exact Path.trans (.step .start ((rows i j same).mpr e)) ih

theorem allows_iff (ok : Bounded g) (rows : Rows g ordinary internal enter leave)
    (normal : ∀ i, i < g.size → History.Normal (seed i))
    (run : MatchedFrontier.Run g (initial g seed) r) (x : Nat) (t : Option Lower.Tag) :
    Allows (r.read x) t ↔ ∀ y, y < g.size →
      PathBounds.Path (MatchedPaths.Step (system ordinary internal enter leave))
        ([], .inl x) ([], .inl y) → Allows (seed y) t := by
  rw [MatchedFrontier.solve_eq ok normal run, solve_iff ok]
  unfold Required
  simp only [MatchedCalls.path_iff, reverse_iff rows]

end Yulang.UnifiedInference.SccProjection.Upper.MatchedSolver
