import Yulang.GeneralDeclarativeI65I74G21FirstIgnoredDisagreement538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRoleGraphBisimulation (ObservationallyEqual observe View)

def nestedErasureTraceGraph538 : SortedGraph537 6 := fun i =>
  (#v[.nominal 1 [(.value,2)],.nominal 1 [(.value,3)],
    .nominal 0 [(.value,3),(.value,4)],.nominal 0 [(.value,3),(.value,5)],
    .ground (.valueBase .bool),.ground (.valueBase .str)] : Vector (SortedNode537 6) 6).get i

def nestedErasureTraceRegistry538 : Registry :=
  [[⟨.value,.invariant⟩,⟨.value,.unused⟩],[⟨.value,.covariant⟩]]

theorem nested_fixture_matches_every_declared_unroll_but_not_the_full_depth_three_view538 :
    EqualInAllDeclaredUnrolls538 nestedErasureTraceGraph538 nestedErasureTraceRegistry538 0 1 ∧
    observe (sortedToGraph537 nestedErasureTraceGraph538) 3 0 ≠
      observe (sortedToGraph537 nestedErasureTraceGraph538) 3 1 := by
  have closed := (typed_graph_closure_is_exactly_total_and_kind_correct537 nestedErasureTraceGraph538).mp (by decide +kernel)
  have table := (declared_registry_check_reads_actual_arity_and_ordered_kinds538
    nestedErasureTraceGraph538 nestedErasureTraceRegistry538).mp (by decide +kernel)
  refine ⟨(erased_graph_equals_exact_bidirectional_comparison_of_all_finite_declared_unrolls538
    closed table (i:=0) (j:=1) rfl rfl).mp ?_,?_⟩
  · intro d
    cases d with
    | zero => rfl
    | succ d => cases d <;> rfl
  · intro same
    have outer := View.nominal.inj same |>.2
    have inner := List.cons.inj outer |>.1
    have equal := View.nominal.inj inner |>.2
    have bad := List.cons.inj (List.cons.inj equal).2 |>.1
    cases bad

theorem an_original_used_prefix_leads_to_the_actual_ignored_second_argument538 :
    ScopeDisagreementTrace538 nestedErasureTraceGraph538 nestedErasureTraceRegistry538 0 1 := by
  apply ScopeDisagreementTrace538.descended (key:=1) (ordinal:=0)
    (as:=[(.value,2)]) (bs:=[(.value,3)]) (p:=⟨.value,.covariant⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro no; cases no
  · apply ScopeDisagreementTrace538.ignored (key:=0) (ordinal:=1) (depth:=1)
      (as:=[(.value,3),(.value,4)]) (bs:=[(.value,3),(.value,5)]) (p:=⟨.value,.unused⟩)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro no; cases no

end Yulang.G21OriginalKind535
