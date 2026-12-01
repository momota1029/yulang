import Yulang.GeneralDeclarativeI65I74I107OriginalCallBoundary550

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds)
open GeneralDeclarativeWitnessFullIntervals357
  (ContextDerives ContextDerivesArgument ContextDerivesArguments)

theorem an_actual_native_child_requires_a_used_declared_value_position
    {table : Registry} {key : Nat} {args : List (Argument Nat)} {y : Endpoint Nat}
    (e : ActiveNativeChild table (.nominal key args) y) :
    ∃ (ps : List Parameter) (i : Nat) (p : Parameter), table[key]? = some ps ∧ ps[i]? = some p ∧ p.kind = .value ∧ p.variance ≠ .unused := by
  cases e with
  | lower tab pos kind used _ => exact ⟨_,_,_,tab,pos,kind,used⟩
  | upper tab pos kind used _ => exact ⟨_,_,_,tab,pos,kind,used⟩

theorem declared_nominal_equality_does_not_move_to_a_different_constructor_or_ordinary_node
    {table : Registry} {m : Assignment550} {key : Nat} {xs : List (Argument Nat)} {y : Endpoint Nat}
    (eq : DeclaredSame table m (.nominal key xs) y) :
    ∃ ys, y = .nominal key ys := by
  cases eq.1
  exact ⟨_,rfl⟩

theorem a_nominal_with_only_unused_parameters_can_take_no_strict_quotient_path
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    {key : Nat} {ps : List Parameter} (installed : table[key]? = some ps)
    (allUnused : ∀ p ∈ ps, p.variance = .unused)
    {strict : Bool} {x y : Endpoint Nat} (route : DeclaredQuotientPath table m extra strict x y)
    (source : ∃ xs, x = .nominal key xs) :
    strict = false := by
  induction route with
  | nil => rfl
  | equiv same _ ih =>
    obtain ⟨xs,rfl⟩ := source
    exact ih (declared_nominal_equality_does_not_move_to_a_different_constructor_or_ordinary_node same)
  | structural edge _ ih =>
    obtain ⟨xs,rfl⟩ := source
    rcases edge with e|e
    · obtain ⟨params,i,p,reg,pos,_,used⟩ := an_actual_native_child_requires_a_used_declared_value_position e
      have same := Option.some.inj (installed.symm.trans reg)
      cases same
      exact False.elim (used (allUnused p (List.mem_of_getElem? pos)))
    · obtain ⟨t,bad⟩ := oldEdges _ _ e
      cases bad

theorem singleton_phantom_values_compare_both_ways_without_reading_their_written_arguments
    (table : Registry) (m : Assignment550) (key : Nat)
    (registered : table[key]? = some [⟨.value,.unused⟩])
    (a b : Bounds (Endpoint Nat)) :
    DeclaredSame table m (.nominal key [.inl a]) (.nominal key [.inl b]) := by
  exact ⟨.nominal registered (.cons (.unusedValue _ a b) (.nil _)),
    .nominal registered (.cons (.unusedValue _ b a) (.nil _))⟩

theorem the_phantom_argument_cannot_be_a_strict_return_in_the_declared_quotient
    (table : Registry) (m : Assignment550) (key : Nat) (name : Nat)
    (registered : table[key]? = some [⟨.value,.unused⟩])
    (extra : Endpoint Nat → Endpoint Nat → Prop)
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t) :
    ¬ DeclaredStrictReturn table m extra (.nominal key [.inl (.point (.ordinary (.var name)))]) := by
  intro path
  have none := a_nominal_with_only_unused_parameters_can_take_no_strict_quotient_path oldEdges registered
    (fun p mem => by have e := List.mem_singleton.mp mem; cases e; rfl) path ⟨_,rfl⟩
  cases none

end Yulang.I107FixedGoals550
