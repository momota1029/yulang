import Yulang.GeneralDeclarativeI65I74I107ShallowComparison550

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds childContext effectiveParameter)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives ContextDerivesArgument ContextDerivesArguments)

def ShallowNative (table : Registry) (root : Endpoint Nat) : Prop :=
  ∀ next, ActiveNativeChild table root next → OrdinaryNode next

theorem when_no_invariant_context_is_inherited_the_effective_parameter_is_its_declared_one
    (p : Parameter) : effectiveParameter false p = p := by
  rcases p with ⟨kind,variance⟩
  cases kind <;> cases variance <;> rfl

private theorem shallow_bounds_transport_across_matching_actual_positions
    {table : Registry} {m : Assignment550} {k : Nat} {ps : List Parameter} {xs ys : List (Argument Nat)}
    (reg : table[k]? = some ps) (pairs : ContextDerivesArguments table m false ps xs ys)
    (shallowL : ShallowNative table (.nominal k xs)) (i : Nat) (p : Parameter)
    (parameter : ps[i]? = some p) (kind : p.kind = .value) (used : p.variance ≠ .unused)
    (b : Bounds (Endpoint Nat)) (right : ys[i]? = some (.inl b)) :
    OrdinaryNode b.lower ∧ OrdinaryNode b.upper := by
  obtain ⟨a,left,typed⟩ := nominal_argument_comparison_reads_the_corresponding_actual_left_and_right_position
    pairs i p parameter (.inl b) right
  rw [when_no_invariant_context_is_inherited_the_effective_parameter_is_its_declared_one] at typed
  have isValue : ∃ aa : Bounds (Endpoint Nat), a = .inl aa := by
    cases typed <;> exact ⟨_,rfl⟩
  obtain ⟨aa,rfl⟩ := isValue
  have lower := shallowL aa.lower (.lower reg parameter kind used left)
  have upper := shallowL aa.upper (.upper reg parameter kind used left)
  obtain ⟨bb,eq,lo,hi⟩ := compared_used_value_intervals_preserve_ordinary_shape_in_both_bounds typed used lower upper
  cases Sum.inl.inj eq
  exact ⟨lo,hi⟩

theorem declared_equality_preserves_an_actual_nominal_whose_active_children_are_ordinary
    {table : Registry} {m : Assignment550} {k : Nat} {xs : List (Argument Nat)} {y : Endpoint Nat}
    (shallowL : ShallowNative table (.nominal k xs)) (same : DeclaredSame table m (.nominal k xs) y) :
    ShallowNative table y := by
  match same.1 with
  | .nominal r pairs =>
    intro x next
    cases next with
    | lower reg index kind used atPos =>
      cases Option.some.inj (reg.symm.trans r)
      exact (shallow_bounds_transport_across_matching_actual_positions reg pairs shallowL _ _ index kind used _ atPos).1
    | upper reg index kind used atPos =>
      cases Option.some.inj (reg.symm.trans r)
      exact (shallow_bounds_transport_across_matching_actual_positions reg pairs shallowL _ _ index kind used _ atPos).2

def NoExtraEdges (_ _ : Endpoint Nat) : Prop := False

theorem no_strict_quotient_path_leaves_an_ordinary_root_when_it_has_no_supplied_extra_edge
    {table : Registry} {m : Assignment550} {strict : Bool} {x y : Endpoint Nat}
    (route : DeclaredQuotientPath table m NoExtraEdges strict x y) (starts : OrdinaryNode x) :
    strict = false ∧ OrdinaryNode y := by
  induction route with
  | nil => exact ⟨rfl,starts⟩
  | equiv eq tail ih =>
    exact ih ((an_actual_declared_comparison_preserves_the_ordinary_versus_nominal_node_sort eq.1).mp starts)
  | structural edge _ _ =>
    obtain ⟨term,rfl⟩ := starts
    rcases edge with e|e <;> cases e

theorem any_strict_quotient_path_from_a_shallow_nominal_with_no_extra_edges_ends_at_an_ordinary_node
    {table : Registry} {m : Assignment550} {strict : Bool} {x y : Endpoint Nat}
    (route : DeclaredQuotientPath table m NoExtraEdges strict x y)
    (shape : ∃ (key : Nat) (args : List (Argument Nat)), x = .nominal key args)
    (shallow : ShallowNative table x) (used : strict = true) : OrdinaryNode y := by
  induction route with
  | nil => cases used
  | equiv eq tail ih =>
    obtain ⟨k,xs,rfl⟩ := shape
    obtain ⟨ys,same⟩ := declared_nominal_equality_does_not_move_to_a_different_constructor_or_ordinary_node eq
    exact ih ⟨k,ys,same⟩ (declared_equality_preserves_an_actual_nominal_whose_active_children_are_ordinary shallow eq) used
  | structural edge tail _ =>
    rcases edge with e|e
    · exact (no_strict_quotient_path_leaves_an_ordinary_root_when_it_has_no_supplied_extra_edge tail (shallow _ e)).2
    · cases e

theorem a_shallow_nominal_cannot_return_through_its_declared_quotient_with_no_extra_edges
    {table : Registry} {m : Assignment550} (k : Nat) (args : List (Argument Nat))
    (shallow : ShallowNative table (.nominal k args)) :
    ¬ DeclaredStrictReturn table m NoExtraEdges (.nominal k args) := by
  intro route
  obtain ⟨t,notNominal⟩ :=
    any_strict_quotient_path_from_a_shallow_nominal_with_no_extra_edges_ends_at_an_ordinary_node
      route ⟨k,args,rfl⟩ shallow rfl
  cases notNominal

end Yulang.I107FixedGoals550
