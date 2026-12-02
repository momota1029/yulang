import Yulang.GeneralDeclarativeI65I74SurfaceJointLeast590

/-! Joint retraction of the actual inferred scheme. A shared regular
graph with the original root layers as parameters recovers the entire
three-slot valuation; no separately chosen output instances are used. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes RegularValueCoalescing

def graftOriginal (a : ValueComponent) {A : Type} (model : Graph Unit A) (val : Fin 3 → A) :
    Graph Unit (Fin 3 ⊕ A) :=
  (fromKnownCache a).instantiate model (fun i => model (val i))

theorem real_scheme_joint_retraction_iff_raw_constraints
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A) :
    RegularNestedModels.Equivalent (graftOriginal a g v) rowLe Sum.inl (fun i => .inr (v i)) ↔
      RegularNestedModels.Models rowLe a.graph originalEdges g v := by
  have inferred := (actual_solver_gives_the_regular_principal_solution a).actualInference
  obtain ⟨cache,solved,same⟩ := (RegularSchemeInference.infer_some_iff _ _ _ _ _).mp inferred
  have eqCache : expectedCache = cache := congrArg RegularSchemeInference.Scheme.cache same
  subst cache
  constructor
  · intro equal
    have left := all_models_fit_the_original_edges_without_reverse_rhs a g (fun i => g (v i))
    have right := RegularNestedModels.models_equivalent rowLe (fun _ => True.intro)
      a.graph originalEdges (graftOriginal a g v) Sum.inl (fun i => .inr (v i)) left equal
    exact (parameter_models_iff a.graph originalEdges expectedCache rowLe g
      (fun i => g (v i)) v).mp right
  · intro fit
    have saturation := RegularNestedModels.saturate_preserves rowLe (fun _ => True.intro)
      (fun _ _ => True.intro) a.graph originalEdges g v fit
    have exactCache := ((NestedValueSolver.solve_some_iff _ _ _ _).mp solved).1
    rw [← exactCache] at saturation
    exact coalesceGraph_retraction a.graph expectedCache rowLe (fun _ => True.intro)
      g v saturation.1 saturation.2

theorem graft_observations_recover_every_original_slot_at_once
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A)
    (fit : RegularNestedModels.Models rowLe a.graph originalEdges g v) (n : Fin 3) :
    Across (graftOriginal a g v) (.inl n) g (v n) ∧
    Across g (v n) (graftOriginal a g v) (.inl n) := by
  have pair := (real_scheme_joint_retraction_iff_raw_constraints a g v).mpr fit n
  have same (d : Nat) :
      observe (graftOriginal a g v) d (.inr (v n)) = observe g d (v n) :=
    parameter_embedding a.graph expectedCache g (fun i => g (v i)) d (v n)
  constructor <;> intro d
  · have h := pair.1 d
    change StructuralBase.Subtype rowLe (observe (graftOriginal a g v) (d+1) (.inl n))
      (observe (graftOriginal a g v) (d+1) (.inr (v n))) at h
    rw [same] at h
    exact h
  · have h := pair.2 d
    change StructuralBase.Subtype rowLe (observe (graftOriginal a g v) (d+1) (.inr (v n)))
      (observe (graftOriginal a g v) (d+1) (.inl n)) at h
    rw [same] at h
    exact h

theorem valid_lossy_raw_valuation_does_not_validate_reverse_rhs (a : ValueComponent) :
    RegularNestedModels.Models rowLe a.graph originalEdges (anyReturnGraph a.nextLabel) anyReturnVal ∧
    ¬ Across (anyReturnGraph a.nextLabel) (anyReturnVal retNode)
      (anyReturnGraph a.nextLabel) (anyReturnVal rhsNode) := by
  refine ⟨lossy_return_still_satisfies_unchanged_edges a,?_⟩
  intro reverse
  have atHead := reverse 0
  exact StructuralBase.top_not_record (.field .empty) atHead

theorem installing_a_raw_reverse_rhs_edge_would_change_the_model_set (a : ValueComponent) :
    RegularNestedModels.Models rowLe a.graph originalEdges (anyReturnGraph a.nextLabel) anyReturnVal ∧
    ¬ RegularNestedModels.Models rowLe a.graph ((retNode,rhsNode)::originalEdges)
      (anyReturnGraph a.nextLabel) anyReturnVal := by
  obtain ⟨fit,reverse⟩ := valid_lossy_raw_valuation_does_not_validate_reverse_rhs a
  exact ⟨fit,fun wrong => reverse (wrong.2 _ (List.mem_cons_self))⟩

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
