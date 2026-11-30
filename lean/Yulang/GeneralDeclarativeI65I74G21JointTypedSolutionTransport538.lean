import Yulang.GeneralDeclarativeI65I74G21TwoAuthoredAlternates538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Registry)
open CommonRoleOutermostResolver (All₂)
open CommonNominalFullCarrier (ArgumentEquivalent Equivalent nominal)

theorem paired_alternate_rhs_has_the_same_nominal_value_in_every_pre_rewrite_solution538
    {table : GraphTable537 n} {m : TypedVertexModel538 n}
    (closed : ExactSortedClosure537 (fun x => (table x).label))
    (fit : TypedGuardedFits538 (fun x => (table x).label) m)
    {first last : List (Kind × Fin n)}
    (support : ∀ e ∈ first, (table e.2).label.kind = e.1)
    (related : SortedEdgeStep538 (CommonRoleGraphBisimulation.ObservationallyEqual table.graph) first last)
    (key : Nat) :
    Equivalent (nominal key (first.map (typedModelEdge538 m)))
      (nominal key (last.map (typedModelEdge538 m))) := by
  apply source_ordered_equivalent_arguments_entail_equivalent_nominal_values538
  induction first generalizing last with
  | nil =>
    cases last
    · exact .nil
    · exact False.elim related
  | cons a as ih =>
    cases last with
    | nil => exact False.elim related
    | cons b bs =>
      obtain ⟨same,obs,rest⟩ := related
      rcases a with ⟨ak,i⟩
      rcases b with ⟨bk,j⟩
      change ak = bk at same
      subst bk
      have eq := finite_typed_target_agreement_is_equivalent_in_the_same_typed_solution538
        closed fit (support (ak,i) (by simp)) obs
      exact .cons eq (ih (fun e he => support e (by simp [he])) rest)

theorem every_original_typed_solution_is_a_solution_after_all_coordinated_rewrites538
    {table : GraphTable537 n} {after : SortedGraph537 n}
    (closed : ExactSortedClosure537 (fun x => (table x).label))
    (raw : JointTypedNominalRewrites538 table after)
    (m : TypedVertexModel538 n) (fit : TypedGuardedFits538 (fun x => (table x).label) m) :
    TypedGuardedFits538 after m := by
  intro i
  rcases raw i with same|⟨key,previous,written,targets,before,next,align⟩
  · rw [same]
    exact fit i
  · rw [next]
    have sides := closed i
    have h := fit i
    change completeSortedNode537 (fun x => (table x).label) (table i).label at sides
    change (match (table i).label with
      | .unresolved _ => False
      | .ground (.valueBase b) => Equivalent (m.values i) (.base b)
      | .ground .emptyEffect => m.effects i = Common.rowEmpty
      | .nominal k xs => Equivalent (m.values i) (nominal k (xs.map (typedModelEdge538 m)))) at h
    rw [before] at sides h
    have same :=
      paired_alternate_rhs_has_the_same_nominal_value_in_every_pre_rewrite_solution538 closed fit sides
        (finite_alternative_pairs_each_original_kind_with_an_equal_observation_target538 align) key
    exact typed_equivalence_is_transitive538 h same

def AgreeOnDeclaredKinds538 (g : SortedGraph537 n) (before after : TypedVertexModel538 n) : Prop :=
  ∀ i, ((g i).kind = .value → Equivalent (before.values i) (after.values i)) ∧
    ((g i).kind = .row → before.effects i = after.effects i)

theorem changing_only_to_equivalent_typed_assignments_preserves_guarded_equations538
    {g : SortedGraph537 n} {before after : TypedVertexModel538 n}
    (closed : ExactSortedClosure537 g) (fit : TypedGuardedFits538 g before)
    (agree : AgreeOnDeclaredKinds538 g before after) :
    TypedGuardedFits538 g after := by
  intro i
  have old := fit i
  have kind := agree i
  have children := closed i
  cases node : g i with
  | unresolved k =>
    rw [node] at old
    exact old
  | ground c =>
    rw [node] at old kind
    cases c
    · have val := kind.1 rfl
      exact typed_equivalence_is_transitive538 ⟨val.2,val.1⟩ old
    · exact (kind.2 rfl).symm.trans old
  | nominal key edges =>
    rw [node] at old kind children
    have everywhere : ∀ e ∈ edges, ArgumentEquivalent (typedModelEdge538 before e) (typedModelEdge538 after e) := by
      intro e chosen
      have target := children e chosen
      rcases e with ⟨k,j⟩
      cases k
      · exact (agree j).1 target
      · exact (agree j).2 target
    have paired : All₂ ArgumentEquivalent
        (edges.map (typedModelEdge538 before)) (edges.map (typedModelEdge538 after)) := by
      clear children old node kind
      induction edges with
      | nil => exact .nil
      | cons e es ih => exact .cons (everywhere e (by simp)) (ih (fun p h => everywhere p (by simp [h])))
    have val := kind.1 rfl
    exact typed_equivalence_is_transitive538
      (typed_equivalence_is_transitive538 ⟨val.2,val.1⟩ old)
      (source_ordered_equivalent_arguments_entail_equivalent_nominal_values538 key paired)

theorem exact_coordinated_rewrites_preserve_the_set_of_typed_solutions538
    {table : GraphTable537 n} {after : SortedGraph537 n} {reg : Registry}
    (closed : ExactSortedClosure537 (fun x => (table x).label))
    (registry : ScopedDeclaredRegistry538 (fun x => (table x).label) reg)
    (raw : JointTypedNominalRewrites538 table after) (m : TypedVertexModel538 n) :
    TypedGuardedFits538 after m ↔ TypedGuardedFits538 (fun x => (table x).label) m := by
  constructor
  · intro final
    let canonical := canonicalTypedModel538 (fun x => (table x).label)
    have original : TypedGuardedFits538 (fun x => (table x).label) canonical :=
      scoped_carrier_supplies_a_genuine_typed_model_of_every_closed_table538 closed
    have copied := every_original_typed_solution_is_a_solution_after_all_coordinated_rewrites538 closed raw canonical original
    have h := joint_rewrites_preserve_kinds_ground_and_closed_registry538 raw closed registry
    apply changing_only_to_equivalent_typed_assignments_preserves_guarded_equations538 closed original
    intro i
    constructor
    · intro kind
      have where' := (h.1 i).trans kind
      have old := all_typed_guarded_models_interpret_value_vertices_up_to_regular_carrier_equality538
        h.2.1 copied i where'
      have new := all_typed_guarded_models_interpret_value_vertices_up_to_regular_carrier_equality538
        h.2.1 final i where'
      exact typed_equivalence_is_transitive538 old ⟨new.2,new.1⟩
    · intro kind
      have where' := (h.1 i).trans kind
      exact (an_actual_typed_fitted_row_is_empty_in_the_supported_fragment538 h.2.1 copied where').trans
        (an_actual_typed_fitted_row_is_empty_in_the_supported_fragment538 h.2.1 final where').symm
  · exact every_original_typed_solution_is_a_solution_after_all_coordinated_rewrites538 closed raw m

end Yulang.G21OriginalKind535
