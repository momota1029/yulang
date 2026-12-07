import Yulang.I143FiniteDiagonal681
import Yulang.I143ArgumentProjection681

namespace Yulang.I143.C681.ProjectionAudit
open Rectangles (T branches)
open C680.DiagonalObservation (sees observedTag)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

private def t (x : T) : T := .arrow x Common.rowEmpty .bottom Common.rowEmpty
private def p (i : Nat) : T := observedTag i

private def composite : T := .mask [4] (.union (.inter (t (p 0)) (t (p 1))) (t (p 3)))

theorem actual_branches :
    branches composite = [[p 0,p 3],[p 1,p 3]] := by rfl

theorem finite_diagonal_three :
    (branches (FiniteDiagonal.finite [0,1,2])).length = 3 ∧
      sees (FiniteDiagonal.finite [0,1,2]) 2 2 ∧
      ¬ sees (FiniteDiagonal.finite [0,1,2]) 0 2 := by
  refine ⟨FiniteDiagonal.finite_count _,(FiniteDiagonal.finite_exact _ _ _).mpr ⟨rfl,by simp⟩,?_⟩
  intro cross
  exact Nat.noConfusion ((FiniteDiagonal.finite_exact _ _ _).mp cross).1

theorem control_actual : Declarative (C680.FreeAxisFamily.input 31 0 1)
    ((.top,Common.rowEmpty) : Computation) := by
  apply (ArgumentProjection.real_condition 31 _).mpr
  refine ⟨CommonEffectTypeNormalisation.subtype_top _,?_⟩
  intro a depth rank C found
  cases depth <;> cases found

end Yulang.I143.C681.ProjectionAudit

#print axioms Yulang.I143.C681.Rectangles.split_arrow
#print axioms Yulang.I143.C681.Rectangles.probe_exact_mask
#print axioms Yulang.I143.C681.Rectangles.rectangles
#print axioms Yulang.I143.C681.FiniteDiagonal.lower
#print axioms Yulang.I143.C681.FiniteDiagonal.singleton_exact
#print axioms Yulang.I143.C681.FiniteDiagonal.finite_exact
#print axioms Yulang.I143.C681.FiniteDiagonal.sharp
#print axioms Yulang.I143.C681.ArgumentProjection.meet_at
#print axioms Yulang.I143.C681.ArgumentProjection.branch_forces
#print axioms Yulang.I143.C681.ArgumentProjection.observeArrow
#print axioms Yulang.I143.C681.ArgumentProjection.outer_exact
#print axioms Yulang.I143.C681.ArgumentProjection.real_condition
#print axioms Yulang.I143.C681.ProjectionAudit.actual_branches
#print axioms Yulang.I143.C681.ProjectionAudit.finite_diagonal_three
#print axioms Yulang.I143.C681.ProjectionAudit.control_actual
