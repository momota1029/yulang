import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveFiniteCache582

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

open NestedValueSolver

private theorem inspect_only_uses_the_one_field_shape (a b : ValueComponent)
    (u v : Fin 3) :
    inspect (a.graph u) (a.graph v) = inspect (b.graph u) (b.graph v) := by
  by_cases hu : u = rhsNode <;> by_cases hv : v = rhsNode <;>
    simp [ValueComponent.graph,hu,hv,inspect,recordCompatible,recordEdges,lookupField]

private theorem rules_only_use_the_one_field_shape (a b : ValueComponent) :
    rules a.graph originalEdges = rules b.graph originalEdges := by
  have g : constructorRules a.graph = constructorRules b.graph := by
    funext edge
    unfold constructorRules
    rw [inspect_only_uses_the_one_field_shape a b]
  have v : variableRules a.graph = variableRules b.graph := by
    funext n
    by_cases h : n = rhsNode <;> simp [variableRules,ValueComponent.graph,h]
  unfold rules
  rw [g,v]

theorem cache_is_independent_of_physical_labels (a : ValueComponent) :
    solve rowCheck a.graph originalEdges = some expectedCache := by
  let b := actualRecursiveComponent
  have ss : saturate a.graph originalEdges = saturate b.graph originalEdges := by
    unfold saturate
    rw [rules_only_use_the_one_field_shape a b]
  have hh : ∀ cache, consistent rowCheck a.graph cache = consistent rowCheck b.graph cache := by
    intro cache
    unfold consistent
    exact congrArg (fun fetch => cache.all fetch)
      (funext (fun edge => congrArg (inspectionAccepted rowCheck)
        (inspect_only_uses_the_one_field_shape a b edge.1 edge.2)))
  dsimp only [solve]
  rw [ss,hh]
  exact written_shape_solver_uses_the_exact_finite_cache

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

