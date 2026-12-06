import AnchoredFork668
import FlowReceipt666

namespace Dots.I134.C668
open Yulang.Effects Yulang.RowFlowSchemes Dots.I134.C666 Dots.I134.C667

def PureRows (flat : FlatProblem n) (v : Fin n → Row K) : Prop :=
  ∀ i, .pure i ∈ flat → v i = []

theorem flat_exact_flow_and_pure (flat : FlatProblem n) (v : Fin n → Row K) :
    FlatModels (rowAlgebra K) flat v ↔ Flow (Reaches flat) v ∧ PureRows flat v := by
  constructor
  · intro model
    refine ⟨fun _ _ p => reaches_le (rowAlgebra K) model p,?_⟩
    intro i h
    have no : RowSubset (v i) [] := model (.pure i) h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ma
    simpa using no a ma
  · rintro ⟨f,pure⟩ c h
    cases c with
    | flow i j =>
      have path : Reaches flat i j := .cons ((mem_successors _ _ _).mpr h) (.nil j)
      exact f i j path
    | pure i =>
      have e := pure i h
      change RowSubset (v i) []
      rw [e]
      exact fun _ x => x

theorem exact_flat_operation_lift {Fam Op Arg : Type} (flat : FlatProblem n)
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) :
    (∃ v, FlatModels (rowAlgebra (OperationKey Fam Op Arg)) flat v ∧
      Extends fixed v ∧ Projects familyOccurrence display v) ↔
    FlatModels (rowAlgebra (EffectKey Fam Arg)) flat display ∧
      FixedOK familyOccurrence (Reaches flat) fixed display ∧
      SharedChoice familyOccurrence (Reaches flat) fixed display := by
  constructor
  · rintro ⟨v,flatModel,fixedHere,proj⟩
    obtain ⟨f,pure⟩ := (flat_exact_flow_and_pure _ _).mp flatModel
    obtain ⟨visible,compatible,choice⟩ := lift_necessities _ _ _ _ _ f fixedHere proj
    have p : PureRows flat display := by
      intro i req
      have z := pure i req
      have incl := (proj i).2
      rw [z] at incl
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a mem
      simpa using incl a mem
    exact ⟨(flat_exact_flow_and_pure _ _).mpr ⟨visible,p⟩,compatible,choice⟩
  · rintro ⟨visible,compatible,choice⟩
    obtain ⟨vf,pure⟩ := (flat_exact_flow_and_pure _ _).mp visible
    obtain ⟨v,flow,anchor,proj⟩ :=
      lift_suffices (List.finRange n) (by intro i; simp) familyOccurrence
        (Reaches flat) (fun i => .nil i) (fun _ _ _ h j => h.append j)
        fixed display vf compatible choice
    have p : PureRows flat v := by
      intro i req
      have z := pure i req
      have incl := (proj i).1
      rw [z] at incl
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ma
      have hm : familyOccurrence a ∈ (v i).map familyOccurrence :=
        List.mem_map.mpr ⟨a,ma,rfl⟩
      simpa using incl _ hm
    exact ⟨v,(flat_exact_flow_and_pure _ _).mpr ⟨flow,p⟩,anchor,proj⟩

/-- The supported solver's row-flow equations admit exact operation lifts
precisely with the shared-interest condition. This theorem does not add
new source forms or extend the actual finite solver's syntax. -/
theorem supported_operation_lift {Fam Op Arg : Type} (problem : Problem n)
    (supportedSyntax : supported problem = true)
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) :
    (∃ v, Models (rowAlgebra (OperationKey Fam Op Arg)) problem v ∧
      Extends fixed v ∧ Projects familyOccurrence display v) ↔
    Models (rowAlgebra (EffectKey Fam Arg)) problem display ∧
      FixedOK familyOccurrence (Reaches (flatten problem)) fixed display ∧
      SharedChoice familyOccurrence (Reaches (flatten problem)) fixed display := by
  rw [← flatten_models_iff _ _ supportedSyntax]
  have rel (v : Fin n → Row (OperationKey Fam Op Arg)) :
      Models (rowAlgebra (OperationKey Fam Op Arg)) problem v ↔
      FlatModels (rowAlgebra (OperationKey Fam Op Arg)) (flatten problem) v :=
    (flatten_models_iff _ _ supportedSyntax _).symm
  simp only [rel]
  exact exact_flat_operation_lift _ fixed display

#print axioms flat_exact_flow_and_pure
#print axioms exact_flat_operation_lift
#print axioms supported_operation_lift

end Dots.I134.C668
