import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePhysicalComponent582

/-! I-114 supporting computation: independent finite graph saturation
for the three-node positive record shape. This is not the proof that
the instantiated scheme is principal or the construction from Tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

def expectedCache : List (NestedValueSolver.Edge 3) :=
  [(itemNode,itemNode),(retNode,retNode),(itemNode,retNode),
    (rhsNode,itemNode),(rhsNode,retNode),(retNode,itemNode)]

def actualRecursiveComponent : ValueComponent := ⟨36,37,43,labelKey "next"⟩

theorem written_shape_solver_uses_the_exact_finite_cache :
    NestedValueSolver.solve rowCheck actualRecursiveComponent.graph originalEdges =
      some expectedCache := by
  decide +kernel

theorem returned_scheme_comes_from_that_actual_solver_call :
    RegularSchemeInference.infer rowCheck actualRecursiveComponent.graph originalEdges itemNode =
      some ⟨actualRecursiveComponent.graph,expectedCache,itemNode⟩ := by
  rw [RegularSchemeInference.infer,written_shape_solver_uses_the_exact_finite_cache]
  rfl

theorem finite_saturation_does_not_add_the_reverse_rhs_edge :
    (retNode,rhsNode) ∉ expectedCache := by decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
