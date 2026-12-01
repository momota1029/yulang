import Yulang.GeneralDeclarativeI65I74I107DeclaredK2Boundary550

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)

inductive EqualityRun551 (table : Registry) (m : Assignment550) :
    Endpoint Nat → Endpoint Nat → Prop where
  | nil (x) : EqualityRun551 table m x x
  | cons {x y z} : DeclaredSame table m x y → EqualityRun551 table m y z →
      EqualityRun551 table m x z

/-- A counted walk alternates blocks of declared equality with actual
structural/source edges. Equality edges do not count as returning steps. -/
inductive CountedDeclaredWalk551 (table : Registry) (m : Assignment550)
    (extra : Endpoint Nat → Endpoint Nat → Prop) : Nat → Endpoint Nat → Endpoint Nat → Prop where
  | done {x z} : EqualityRun551 table m x z → CountedDeclaredWalk551 table m extra 0 x z
  | take {x here next z n} : EqualityRun551 table m x here →
      (ActiveNativeChild table here next ∨ extra here next) →
      CountedDeclaredWalk551 table m extra n next z →
      CountedDeclaredWalk551 table m extra (n+1) x z

theorem prepend_declared_equality_to_counted_path551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    {x y z n} (same : DeclaredSame table m x y) (walk : CountedDeclaredWalk551 table m extra n y z) :
    CountedDeclaredWalk551 table m extra n x z := by
  cases walk with
  | done eq => exact .done (.cons same eq)
  | take eq step later => exact .take (.cons same eq) step later

theorem prepend_declared_equality_run_to_original_path551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    {x y z strict} (eq : EqualityRun551 table m x y)
    (rest : DeclaredQuotientPath table m extra strict y z) :
    DeclaredQuotientPath table m extra strict x z := by
  induction eq with
  | nil => exact rest
  | cons same tail ih => exact .equiv same (ih rest)

theorem the_flag_of_an_original_quotient_path_is_exactly_its_positive_structural_count551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    {strict x y} (path : DeclaredQuotientPath table m extra strict x y) :
    ∃ n, CountedDeclaredWalk551 table m extra n x y ∧ (strict = true ↔ 0 < n) := by
  induction path with
  | nil x => exact ⟨0,.done (.nil x),by simp⟩
  | equiv same rest ih =>
    obtain ⟨n,walk,flag⟩ := ih
    exact ⟨n,prepend_declared_equality_to_counted_path551 same walk,flag⟩
  | structural step rest ih =>
    obtain ⟨n,walk,_⟩ := ih
    exact ⟨n+1,.take (.nil _) step walk,by simp⟩

theorem a_counted_path_restores_the_original_quotient_path_and_its_flag551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    {n x z} (walk : CountedDeclaredWalk551 table m extra n x z) :
    DeclaredQuotientPath table m extra (decide (0 < n)) x z := by
  induction walk with
  | done eq =>
    exact prepend_declared_equality_run_to_original_path551 eq (.nil _)
  | take eq step rest ih =>
    simpa using prepend_declared_equality_run_to_original_path551 eq (.structural step ih)

theorem a_declared_return_is_exactly_a_cycle_with_positive_original_edge_count551
    (table : Registry) (m : Assignment550) (extra : Endpoint Nat → Endpoint Nat → Prop)
    (root : Endpoint Nat) :
    DeclaredStrictReturn table m extra root ↔
      ∃ n, CountedDeclaredWalk551 table m extra (n+1) root root := by
  constructor
  · intro ret
    obtain ⟨n,walk,flag⟩ := the_flag_of_an_original_quotient_path_is_exactly_its_positive_structural_count551 ret
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ (flag.mp rfl))
    | succ n => exact ⟨n,walk⟩
  · rintro ⟨n,walk⟩
    simpa [DeclaredStrictReturn] using a_counted_path_restores_the_original_quotient_path_and_its_flag551 walk

end Yulang.I107FixedGoals550
