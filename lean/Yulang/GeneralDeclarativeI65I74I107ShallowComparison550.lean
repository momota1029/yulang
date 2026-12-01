import Yulang.GeneralDeclarativeI65I74I107UnusedPath550

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds childContext effectiveParameter)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives ContextDerivesArgument ContextDerivesArguments)

def OrdinaryNode (e : Endpoint Nat) : Prop := ∃ t, e = .ordinary t

theorem an_actual_declared_comparison_preserves_the_ordinary_versus_nominal_node_sort
    {table : Registry} {m : Assignment550} {c : Bool} {a b : Endpoint Nat}
    (d : ContextDerives table m c a b) : OrdinaryNode a ↔ OrdinaryNode b := by
  cases d with
  | ordinary _ => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  | nominal _ _ => constructor <;> rintro ⟨_,h⟩ <;> cases h

theorem compared_used_value_intervals_preserve_ordinary_shape_in_both_bounds
    {table : Registry} {m : Assignment550} {c : Bool} {p : Parameter}
    {a : Bounds (Endpoint Nat)} {b : Argument Nat}
    (d : ContextDerivesArgument table m c p (.inl a) b) (used : p.variance ≠ .unused)
    (al : OrdinaryNode a.lower) (au : OrdinaryNode a.upper) :
    ∃ rb : Bounds (Endpoint Nat), b = .inl rb ∧ OrdinaryNode rb.lower ∧ OrdinaryNode rb.upper := by
  cases d with
  | covariantValue d =>
    have br := (an_actual_declared_comparison_preserves_the_ordinary_versus_nominal_node_sort d).mp al
    exact ⟨_,rfl,br,br⟩
  | contravariantValue d =>
    have br := (an_actual_declared_comparison_preserves_the_ordinary_versus_nominal_node_sort d).mpr al
    exact ⟨_,rfl,br,br⟩
  | invariantValue da db ab ba =>
    exact ⟨_,rfl,(an_actual_declared_comparison_preserves_the_ordinary_versus_nominal_node_sort ba).mpr au,
      (an_actual_declared_comparison_preserves_the_ordinary_versus_nominal_node_sort ab).mp al⟩
  | unusedValue =>
    exact False.elim (used rfl)

theorem nominal_argument_comparison_reads_the_corresponding_actual_left_and_right_position
    {table : Registry} {m : Assignment550} {c : Bool} {ps : List Parameter} {as bs : List (Argument Nat)}
    (d : ContextDerivesArguments table m c ps as bs) (i : Nat) (p : Parameter)
    (pos : ps[i]? = some p) (b : Argument Nat) (right : bs[i]? = some b) :
    ∃ a, as[i]? = some a ∧
      ContextDerivesArgument table m (childContext c p) (effectiveParameter c p) a b := by
  induction i generalizing ps as bs with
  | zero =>
    cases d with
    | nil => simp at pos
    | cons pair rest =>
      cases Option.some.inj pos
      cases Option.some.inj right
      exact ⟨_,rfl,pair⟩
  | succ i ih =>
    cases d with
    | nil => simp at pos
    | cons pair rest => exact ih rest pos right

end Yulang.I107FixedGoals550
