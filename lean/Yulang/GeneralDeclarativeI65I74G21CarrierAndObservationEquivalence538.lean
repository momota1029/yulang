import Yulang.GeneralDeclarativeI65I74G21TypedObservationStep538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open CommonNominalFullCarrier (Row Ty observeTy Equivalent Subtype)

def CarrierVertexSame538 (g : SortedGraph537 n) (i j : Fin n) : Prop :=
  (g i).kind = (g j).kind ∧
    ((g i).kind = .value → Equivalent (sortedCarrier538 g i) (sortedCarrier538 g j))

theorem compared_sorted_edges_agree_in_their_actual_target_kinds_and_carriers538
    {g : SortedGraph537 n} {first last}
    (same : CarrierEdgesSame538 g first last)
    (kindLeft : ∀ e ∈ first, (g e.2).kind = e.1)
    (kindRight : ∀ e ∈ last, (g e.2).kind = e.1) :
    SortedEdgeStep538 (CarrierVertexSame538 g) first last := by
  induction first generalizing last with
  | nil =>
    cases last
    · trivial
    · exact False.elim same
  | cons a as ih =>
    cases last with
    | nil => exact False.elim same
    | cons b bs =>
      obtain ⟨⟨k,pair⟩,tail⟩ := same
      refine ⟨k,?_,ih tail (fun e m => kindLeft e (by simp [m]))
        (fun e m => kindRight e (by simp [m]))⟩
      rw [CarrierVertexSame538,kindLeft a (by simp),kindRight b (by simp)]
      exact ⟨k,pair⟩

theorem closed_sorted_value_is_a_base_or_a_nominal538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g)
    (i : Fin n) (kind : (g i).kind = .value) :
    (∃ b, g i = .ground (.valueBase b)) ∨ (∃ key args, g i = .nominal key args) := by
  have ci := closed i
  cases node : g i with
  | unresolved k =>
    rw [node] at ci
    exact False.elim ci
  | ground c =>
    cases c
    · exact .inl ⟨_,rfl⟩
    · simp [node,SortedNode537.kind,GroundColor537.kind] at kind
  | nominal key args => exact .inr ⟨key,args,rfl⟩

theorem native_carrier_equivalence_gives_a_same_head_and_all_typed_child_pairs538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g) (i j : Fin n)
    (same : CarrierVertexSame538 g i j) :
    SortedNodeStep538 g (CarrierVertexSame538 g) i j := by
  cases kind : (g i).kind with
  | row =>
    have k' := same.1.symm.trans kind
    simp [SortedNodeStep538,a_verified_row_vertex_is_an_empty_effect_ground538 closed kind,
      a_verified_row_vertex_is_an_empty_effect_ground538 closed k']
  | value =>
    have equiv := same.2 kind
    have k' := same.1.symm.trans kind
    rcases closed_sorted_value_is_a_base_or_a_nominal538 closed i kind with ⟨a,hi⟩|⟨k,as,hi⟩ <;>
      rcases closed_sorted_value_is_a_base_or_a_nominal538 closed j k' with ⟨b,hj⟩|⟨l,bs,hj⟩
    · have order := equiv.1
      rw [role_ground_value_is_compiled_to_its_existing_carrier_base538 hi,
        role_ground_value_is_compiled_to_its_existing_carrier_base538 hj] at order
      have eq := distinct_value_bases_never_compare_in_the_full_carrier538 order
      simp [SortedNodeStep538,hi,hj,eq]
    · have order := equiv.2
      rw [role_ground_value_is_compiled_to_its_existing_carrier_base538 hi] at order
      exact False.elim (full_carrier_nominal_head_is_not_a_ground_value538 hj a order)
    · have order := equiv.1
      rw [role_ground_value_is_compiled_to_its_existing_carrier_base538 hj] at order
      exact False.elim (full_carrier_nominal_head_is_not_a_ground_value538 hi b order)
    · obtain ⟨equal,child⟩ := (sorted_nominal_carrier_subtype_exposes_exact_ordered_argument_equivalence538 hi hj).mp equiv.1
      have il := closed i
      have jl := closed j
      rw [hi] at il
      rw [hj] at jl
      simp only [SortedNodeStep538,hi,hj]
      exact ⟨equal,compared_sorted_edges_agree_in_their_actual_target_kinds_and_carriers538 child il jl⟩

theorem every_sorted_step_preserves_the_actual_finite_carrier_observations538
    {g : SortedGraph537 n} {R : Fin n → Fin n → Prop}
    (step : ∀ i j, R i j → SortedNodeStep538 g R i j) :
    ∀ d i j, R i j → observeTy d (sortedCarrier538 g i) = observeTy d (sortedCarrier538 g j) := by
  intro d
  induction d with
  | zero =>
    intro i j h
    have result := step i j h
    cases hi : g i <;> cases hj : g j <;> simp only [SortedNodeStep538,hi,hj] at result
    all_goals try exact False.elim result
    case ground.ground a b =>
      subst b
      cases a <;> simp [observeTy, sortedCarrier538, sortedState538, sortedBlockLayer538, hi,hj,
        CommonNominalSyntax.Layer.map]
    case nominal.nominal k as l bs =>
      obtain ⟨tag,children⟩ := result
      rw [sorted_nominal_observation_exposes_the_ordered_typed_edges538 hi,
          sorted_nominal_observation_exposes_the_ordered_typed_edges538 hj,tag]
      have obsEqual := paired_sorted_edges_have_entire_ordered_mapped_lists538 (f:=sortedViewEdge538 g 0)
        (fun a b kinds _ => by
          rcases a with ⟨ak,i⟩
          rcases b with ⟨bk,j⟩
          change ak = bk at kinds
          subst bk
          cases ak <;> rfl) children
      rw [obsEqual]
  | succ d ih =>
    intro i j h
    have result := step i j h
    cases hi : g i <;> cases hj : g j <;> simp only [SortedNodeStep538,hi,hj] at result
    all_goals try exact False.elim result
    case ground.ground a b =>
      subst b
      cases a <;> simp [observeTy, sortedCarrier538, sortedState538, sortedBlockLayer538, hi,hj,
        CommonNominalSyntax.Layer.map]
    case nominal.nominal k as l bs =>
      obtain ⟨tag,children⟩ := result
      rw [sorted_nominal_observation_exposes_the_ordered_typed_edges538 hi,
          sorted_nominal_observation_exposes_the_ordered_typed_edges538 hj,tag]
      have obsEqual := paired_sorted_edges_have_entire_ordered_mapped_lists538 (f:=sortedViewEdge538 g (d+1))
        (fun a b kinds rel => by
          rcases a with ⟨ak,i⟩
          rcases b with ⟨bk,j⟩
          change ak = bk at kinds
          subst bk
          cases ak
          · simp only [sortedViewEdge538,sort_value_observation_consumes_one_block_constructor538]
            exact congrArg Sum.inl (ih i j rel)
          · rfl) children
      rw [obsEqual]

theorem closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g) (i j : Fin n) :
    ObservationallyEqual (sortedToGraph537 g) i j ↔ CarrierVertexSame538 g i j := by
  constructor
  · intro eq
    have mode := typed_graph_observational_equality_never_identifies_different_channels537
      ((typed_graph_closure_is_exactly_total_and_kind_correct537 g).mpr closed) eq
    have obs : ∀ d, observeTy d (sortedCarrier538 g i) = observeTy d (sortedCarrier538 g j) :=
      fun d => every_sorted_step_preserves_the_actual_finite_carrier_observations538
        (R := ObservationallyEqual (sortedToGraph537 g))
        (fun _ _ h => every_exact_typed_graph_observation_pair_is_a_sorted_step538 closed h) d i j eq
    refine ⟨mode,fun _ => ⟨fun d => ?_,fun d => ?_⟩⟩
    · rw [obs d]; exact CommonNominalFullDemand.producerLe_refl _
    · rw [obs d]; exact CommonNominalFullDemand.producerLe_refl _
  · exact every_sorted_step_relation_preserves_all_finite_graph_observations538
      (native_carrier_equivalence_gives_a_same_head_and_all_typed_child_pairs538 closed) i j

end Yulang.G21OriginalKind535
