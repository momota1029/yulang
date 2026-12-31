import Yulang.DemandProjectForm
import Yulang.DemandSpineSize

/-!
# Projection size with one body guard

Input demands remain single atoms. Only result demands pay for value
and effect tests. We count the guard once, even when a use contains
many result demands, and give a second bound in terms of the original
consumer circuit and the sizes of its target types. These bounds count
circuit nodes, excluding the contents of stored rows and the cost of
checking concrete subtypes.
-/

namespace Yulang.Demand.Interface

open Inference (Comp)
open SignedStructural
open StructuralDecisions (nodes)

variable {n d : Nat} {ι K α : Type}
local notation "C" => Comp (model d K)

private theorem conj_le (p q : Circuit α) :
    (p.conj q).nodeCount ≤ 1 + p.nodeCount + q.nodeCount := by
  unfold Circuit.conj
  split <;> simp only [Circuit.nodeCount] <;> omega

variable [DecidableEq K]

theorem Port.test_size_le (p : Port ι d K) (c : C) :
    (p.test c).nodeCount ≤ 1 + p.out.width * nodes c.1 + p.fx.nodeCount :=
  Nat.le_trans (conj_le ..) (Nat.add_le_add
    (Nat.add_le_add_left (Output.test_size_le p.out c.1) _) (Footprint.test_size_le p.fx c.2))

namespace Form

private def expandGoal (p : Form (Fin n) d K) :
    Spine.Goal n C → Circuit (Test (Fin n) d K) := fun
  | .inl (i, c) => .atom (.lo i c)
  | .inr c => p.port.test c

private theorem project_eq (p : Form (Fin n) d K) (q : Circuit C) :
    p.project q = Circuit.conj p.guard
      ((q.subst (Spine.describe n (Nat.le_refl n))).subst (expandGoal p)) := by
  unfold project
  congr 2
  funext a
  rcases a with ⟨i, c⟩ | c <;> rfl

private theorem expand_bound (p : Form (Fin n) d K) (g : Circuit (Spine.Goal n C)) :
    let outputs := g.atoms.filterMap Sum.getRight?
    let count := (g.subst (expandGoal p)).nodeCount
    count ≤ g.nodeCount +
      (outputs.map fun c => p.port.out.width * nodes c.1 + p.port.fx.nodeCount).sum ∧
    count ≤ p.port.out.width * Spine.weighted Spine.goalNodes g +
      (1 + p.port.fx.nodeCount) * outputs.length := by
  have pos := p.port.out.width_pos
  induction g with
  | yes | no =>
    simp [Circuit.subst, Circuit.nodeCount, Spine.weighted, pos]
  | atom a =>
    rcases a with ⟨i, c⟩ | c
    · have size : 1 ≤ nodes c.1 := by
        generalize c.1 = t
        cases t <;> simp only [nodes] <;> omega
      have lower := Nat.mul_le_mul pos size
      simp [Circuit.subst, Circuit.nodeCount, expandGoal, Spine.weighted,
        Spine.goalNodes]
      exact lower
    · have test := p.port.test_size_le c
      simp [Circuit.subst, Circuit.nodeCount, expandGoal, Spine.weighted,
        Spine.goalNodes, Sum.getRight?]
      omega
  | both l r hl hr | either l r hl hr =>
    simp only [Circuit.subst, Circuit.nodeCount, Circuit.atoms_both, Circuit.atoms_either,
      List.filterMap_append, List.map_append, List.sum_append, List.length_append,
      Spine.weighted, Nat.mul_add, Nat.mul_one] at *
    omega

/-- Per-demand bound. A target that never inspects the result incurs
no charge for the output port, regardless of the number of input tests. -/
theorem project_size_le (p : Form (Fin n) d K) (q : Circuit C) :
    let goals := q.subst (Spine.describe n (Nat.le_refl n))
    let outputs := goals.atoms.filterMap Sum.getRight?
    (p.project q).nodeCount ≤ 1 + p.guard.nodeCount + goals.nodeCount +
      (outputs.map fun c => p.port.out.width * nodes c.1 + p.port.fx.nodeCount).sum := by
  let g := q.subst (Spine.describe n (Nat.le_refl n))
  have cost := (expand_bound p g).1
  rw [project_eq]
  refine Nat.le_trans (conj_le p.guard (g.subst (expandGoal p))) ?_
  dsimp only [g] at *
  omega

omit [DecidableEq K] in
theorem consumer_size_eq (q : Circuit C) :
    Spine.weighted (fun c => nodes c.1) q =
      q.nodeCount + (q.atoms.map fun c => nodes c.1 - 1).sum := by
  induction q with
  | yes | no => simp [Spine.weighted, Circuit.nodeCount]
  | atom c =>
    have pos : 1 ≤ nodes c.1 := by
      generalize c.1 = t
      cases t <;> simp only [nodes] <;> omega
    simp [Spine.weighted, Circuit.nodeCount]
    omega
  | _ =>
    simp only [Spine.weighted, Circuit.nodeCount, Circuit.atoms_both, Circuit.atoms_either,
      List.map_append, List.sum_append]
    omega

/-- Bound using the original uses, before the arrows are decomposed.
Each target atom contributes the size of its type tree in place of one
circuit node. No factor depending on the number of arguments is needed. -/
theorem project_weighted_le (p : Form (Fin n) d K) (q : Circuit C) :
    let size := Spine.weighted (fun c => nodes c.1) q
    (p.project q).nodeCount ≤ 1 + p.guard.nodeCount + p.port.out.width * size +
      (1 + p.port.fx.nodeCount) * ((size + 1) / 2) := by
  let g := q.subst (Spine.describe n (Nat.le_refl n))
  let size := Spine.weighted (fun c => nodes c.1) q
  have left : Spine.weighted Spine.goalNodes g ≤ size :=
    Spine.subst_weighted n (Nat.le_refl n) q
  have right : (g.atoms.filterMap Sum.getRight?).length ≤ (size + 1) / 2 := by
    have count : 2 * g.atomCount ≤ size + 1 := Spine.subst_atoms_le n (Nat.le_refl n) q
    have sub := List.length_filterMap_le Sum.getRight? g.atoms
    rw [Circuit.atoms_length] at sub
    omega
  rw [project_eq]
  refine Nat.le_trans (conj_le p.guard (g.subst (expandGoal p))) ?_
  have bound := Nat.le_trans (expand_bound p g).2
    (Nat.add_le_add (Nat.mul_le_mul_left _ left) (Nat.mul_le_mul_left _ right))
  dsimp only [size] at *
  omega

end Form
end Yulang.Demand.Interface
