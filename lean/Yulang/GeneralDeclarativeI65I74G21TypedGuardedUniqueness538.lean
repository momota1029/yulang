import Yulang.GeneralDeclarativeI65I74G21TypedGuardedModel538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Row Ty FiniteArgument Equivalent nominal observeTy argumentAt)
open CommonNominalFullDemand (ProducerEq producerEq_refl producerEq_symm producerEq_trans
  nominal_finite_invariant_exact)

private theorem finite_argument_pair_symm538 {a b : FiniteArgument}
    (h : CommonNominalFullDemand.ArgumentEquivalent (leRow:=Common.rowLe) a b) :
    CommonNominalFullDemand.ArgumentEquivalent (leRow:=Common.rowLe) b a := by
  cases a <;> cases b
  all_goals first | exact h | exact ⟨h.2,h.1⟩

theorem equal_ordered_finite_arguments_imply_full_nominal_observations_compare_both_ways538
    {A : Type} (written : List A) (f g : A → FiniteArgument) (key : Nat)
    (pair : ∀ p ∈ written, CommonNominalFullDemand.ArgumentEquivalent
       (leRow:=Common.rowLe) (f p) (g p)) :
    ProducerEq Common.rowLe (.nominal key (written.map f)) (.nominal key (written.map g)) := by
  have byIndex (l r : A → FiniteArgument)
      (arg : ∀ p ∈ written, CommonNominalFullDemand.ArgumentEquivalent (leRow:=Common.rowLe) (l p) (r p)) :
      CommonNominalFullDemand.ArgumentsEquivalent (leRow:=Common.rowLe) (written.map l) (written.map r) := by
    intro i x y hx hy
    rw [List.getElem?_map] at hx hy
    obtain ⟨a,ha,ax⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b,hb,by'⟩ := Option.map_eq_some_iff.mp hy
    have equal : a = b := Option.some.inj (ha.symm.trans hb)
    subst b
    rw [←ax,←by']
    exact arg a (List.mem_of_getElem? ha)
  have l := byIndex f g pair
  have r := byIndex g f (fun p h => finite_argument_pair_symm538 (pair p h))
  have exactForward :=
    nominal_finite_invariant_exact Common.rowLe_refl Common.rowLe_trans key key (written.map f) (written.map g)
  have exactReverse :=
    nominal_finite_invariant_exact Common.rowLe_refl Common.rowLe_trans key key (written.map g) (written.map f)
  exact ⟨exactForward.mpr ⟨rfl,by simp,l⟩,exactReverse.mpr ⟨rfl,by simp,r⟩⟩

theorem finite_typed_edge_is_stable_as_value_consumes_one_depth_and_row_is_empty538
    {g : SortedGraph537 n} {m : TypedVertexModel538 n}
    (closed : ExactSortedClosure537 g) (fit : TypedGuardedFits538 g m)
    (d : Nat) (edge : Kind × Fin n) (kind : (g edge.2).kind = edge.1)
    (previous : ∀ t < d, ∀ j, (g j).kind = .value →
      ProducerEq Common.rowLe (observeTy t (m.values j)) (observeTy t (sortedCarrier538 g j))) :
    CommonNominalFullDemand.ArgumentEquivalent (leRow:=Common.rowLe)
      (argumentAt d (typedModelEdge538 m edge)) (sortedViewEdge538 g d edge) := by
  rcases edge with ⟨k,j⟩
  cases k
  · cases d with
    | zero => exact producerEq_refl _
    | succ d =>
      change ProducerEq Common.rowLe (observeTy d (m.values j)) (observeTy d (sortedCarrier538 g j))
      exact previous d (Nat.lt_succ_self _) j kind
  · have eq := an_actual_typed_fitted_row_is_empty_in_the_supported_fragment538 closed fit kind
    simp only [typedModelEdge538,argumentAt,Sum.map,sortedViewEdge538,eq,
      CommonNominalFullDemand.ArgumentEquivalent]
    exact ⟨Common.rowLe_refl _,Common.rowLe_refl _⟩

theorem every_typed_solution_agrees_with_canonical_carrier_in_each_finite_demand538
    {g : SortedGraph537 n} {m : TypedVertexModel538 n}
    (closed : ExactSortedClosure537 g) (fit : TypedGuardedFits538 g m) (d : Nat) :
    ∀ j, (g j).kind = .value → ProducerEq Common.rowLe
      (observeTy d (m.values j)) (observeTy d (sortedCarrier538 g j)) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j kind
    have rule := fit j
    rcases closed_sorted_value_is_a_base_or_a_nominal538 closed j kind with ⟨b,ground⟩|⟨key,args,nom⟩
    · rw [ground] at rule
      rw [role_ground_value_is_compiled_to_its_existing_carrier_base538 ground]
      exact ⟨rule.1 d,rule.2 d⟩
    · rw [nom] at rule
      have edgeKind := closed j
      rw [nom] at edgeKind
      let f := argumentAt d ∘ typedModelEdge538 m
      let f' := sortedViewEdge538 g d
      have nominalViews :=
        equal_ordered_finite_arguments_imply_full_nominal_observations_compare_both_ways538 args f f' key
          (fun p on => finite_typed_edge_is_stable_as_value_consumes_one_depth_and_row_is_empty538 closed fit d p (edgeKind p on) ih)
      rw [sorted_nominal_observation_exposes_the_ordered_typed_edges538 nom]
      have fromRule : ProducerEq Common.rowLe (observeTy d (m.values j))
          (.nominal key (args.map f)) := by
        have h : ProducerEq Common.rowLe (observeTy d (m.values j))
            (observeTy d (nominal key (args.map (typedModelEdge538 m)))) :=
          ⟨rule.1 d,rule.2 d⟩
        simpa only [CommonNominalFullCarrier.observe_nominal,List.map_map,f] using h
      exact producerEq_trans fromRule nominalViews

theorem all_typed_guarded_models_interpret_value_vertices_up_to_regular_carrier_equality538
    {g : SortedGraph537 n} {m : TypedVertexModel538 n}
    (closed : ExactSortedClosure537 g) (fit : TypedGuardedFits538 g m) (i : Fin n)
    (kind : (g i).kind = .value) :
    Equivalent (m.values i) (sortedCarrier538 g i) := by
  let same := fun d => every_typed_solution_agrees_with_canonical_carrier_in_each_finite_demand538 closed fit d i kind
  exact ⟨fun d => (same d).1,fun d => (same d).2⟩

end Yulang.G21OriginalKind535
