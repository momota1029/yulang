import Yulang.GeneralDeclarativeI65I74I107UnusedPath550

/-! A positive K2 certificate for a declared head with no used
value edges. A live row constraint does not become a value edge. -/
namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State)
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (Endpoint Argument)

theorem no_strict_return_from_a_head_with_no_used_value_position572
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    (sourceOrdinary : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    {key : Nat} {ps : List Parameter} (installed : table[key]? = some ps)
    (noValue : ∀ p ∈ ps, p.kind = .value → p.variance = .unused)
    {strict : Bool} {x y : Endpoint Nat} (route : DeclaredQuotientPath table m extra strict x y)
    (source : ∃ xs, x = .nominal key xs) :
    strict = false := by
  induction route with
  | nil => rfl
  | equiv same _ ih =>
    obtain ⟨xs,rfl⟩ := source
    exact ih (declared_nominal_equality_does_not_move_to_a_different_constructor_or_ordinary_node same)
  | structural edge _ _ =>
    obtain ⟨xs,rfl⟩ := source
    rcases edge with declared | actual
    · obtain ⟨params,_,p,reg,pos,kind,used⟩ :=
        an_actual_native_child_requires_a_used_declared_value_position declared
      cases Option.some.inj (installed.symm.trans reg)
      exact (used (noValue p (List.mem_of_getElem? pos) kind)).elim
    · obtain ⟨_,bad⟩ := sourceOrdinary _ _ actual
      cases bad

/-- Only positive evidence at this exact declared constructor. A
different constructor or ordinary root is unsupported, not rejected
by Yulang. Extra original edges are confined to ordinary sources. -/
def noUsedValueBoundary572 (s : State) (extra : Endpoint Nat → Endpoint Nat → Prop)
    (sourceOrdinary : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    (key : Nat) (ps : List Parameter) (installed : s.modes[key]? = some ps)
    (noValue : ∀ p ∈ ps, p.kind = .value → p.variance = .unused) :
    PositiveK2Boundary s where
  extraOriginal := extra
  extraOrdinary := sourceOrdinary
  check := fun
    | .ordinary _ => false
    | .nominal name _ => decide (name = key)
  noReturn := by
    intro a accepted _ _ path
    cases a with
    | ordinary _ => contradiction
    | nominal name xs =>
      have same : name = key := of_decide_eq_true accepted
      subst name
      have impossible := no_strict_return_from_a_head_with_no_used_value_position572
        sourceOrdinary installed noValue path ⟨xs,rfl⟩
      cases impossible

end Yulang.I107FixedGoals550
