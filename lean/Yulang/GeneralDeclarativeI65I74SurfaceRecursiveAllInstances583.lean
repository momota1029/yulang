import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveCoalesced583

/-! Spec §10.21 distinguishes the inferred scheme's entire family from
the least instantiated answer used for the unary positive observation. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

open RegularValueTypes RegularValueCoalescing RegularSchemeInference

theorem entire_inferred_scheme_keeps_exactly_the_original_item_instances
    (a : ValueComponent) {State : Type} (model : Graph Unit State)
    (target : Layer Unit State) :
    (fromKnownCache a).Instance rowLe model target ↔
      ConstrainedInstance a.graph originalEdges itemNode rowLe model target := by
  have found := (actual_solver_gives_the_regular_principal_solution a).actualInference
  have exactness := infer_principal_exact rowCheck rowLe
    (fun _ => True.intro) (fun _ _ => True.intro)
    (fun _ _ => ⟨fun _ => True.intro,fun _ => rfl⟩)
    a.graph originalEdges itemNode model target
  constructor
  · intro member
    exact exactness.mp ⟨_,found,member⟩
  · intro constrained
    obtain ⟨s,inf,member⟩ := exactness.mpr constrained
    have e : s = fromKnownCache a := Option.some.inj (inf.symm.trans found)
    exact e ▸ member

theorem all_models_fit_the_original_edges_without_reverse_rhs
    (a : ValueComponent) {State : Type} (parameters : Graph Unit State)
    (parameter : Fin 3 → Layer Unit State) :
    RegularNestedModels.Models rowLe a.graph originalEdges
      ((fromKnownCache a).instantiate parameters parameter) Sum.inl :=
  infer_sound rowCheck rowLe (fun _ _ _ => True.intro) a.graph originalEdges itemNode
    (actual_solver_gives_the_regular_principal_solution a).actualInference parameters parameter

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
