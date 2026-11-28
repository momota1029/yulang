import Yulang.GeneralDeclarativeI65I74G06WholeHead499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Bounds)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativePoint320 (FrozenReads)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeSubstitution320 (logical)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralNominalExpressionIntervals237 (reads)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open OpenTail414 (checkGeneralWhereBounds496 check_general_where_bounds_exact496
  checkDirectBound496 check_direct_bound_bool_exact496)

def checkG06FrozenArgument499 (s : GeneralDeclarativeHead320.State) (cap : Capture) : Bool :=
  checkGeneralWhereBounds496 s cap &&
    (checkDirectBound496 s cap.center cap.lower && checkDirectBound496 s cap.upper cap.center)

theorem g06_original_read_checks_both_reverse_bounds499
    (s : GeneralDeclarativeHead320.State) (cap : Capture) :
    checkG06FrozenArgument499 s cap = true ↔
      Bounds s cap ∧ Bound s.normal cap.center cap.lower ∧ Bound s.normal cap.upper cap.center := by
  simp [checkG06FrozenArgument499,check_general_where_bounds_exact496,check_direct_bound_bool_exact496]

def checkG06FrozenReads499 (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (code : Expr) : Bool :=
  (reads code).all (fun n => checkG06FrozenArgument499 s (capture n))

theorem g06_frozen_read_test_ranges_over_only_actual_mode_sensitive_binders499
    (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture) (code : Expr) :
    checkG06FrozenReads499 s capture code = true ↔ FrozenReads s capture code := by
  simp [checkG06FrozenReads499,List.all_eq_true,FrozenReads,g06_original_read_checks_both_reverse_bounds499]

def G06WholeEndpointHead499 (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (capture : Nat → Capture) (a : Capture) (p : Pattern) : Prop :=
  Bounds s a ∧ ∃ code, translate cat interp p = some code ∧ FrozenReads s capture code ∧
    ⟨a.lower,logical capture .lower code⟩ ∈ s.equations ∧
    ⟨a.upper,logical capture .upper code⟩ ∈ s.equations

def checkG06WholeEndpointHead499 (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (capture : Nat → Capture) (a : Capture) (p : Pattern) : Bool :=
  match translate cat interp p with
  | none => false
  | some code => checkGeneralWhereBounds496 s a && (checkG06FrozenReads499 s capture code &&
      (decide (⟨a.lower,logical capture .lower code⟩ ∈ s.equations) &&
        decide (⟨a.upper,logical capture .upper code⟩ ∈ s.equations)))

theorem g06_whole_endpoint_checker_is_exact_without_any_center_equation499
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (capture : Nat → Capture) (a : Capture) (p : Pattern) :
    checkG06WholeEndpointHead499 s cat interp capture a p = true ↔
      G06WholeEndpointHead499 s cat interp capture a p := by
  cases compiled : translate cat interp p with
  | none => simp [checkG06WholeEndpointHead499,G06WholeEndpointHead499,compiled]
  | some code => simp [checkG06WholeEndpointHead499,G06WholeEndpointHead499,compiled,
      check_general_where_bounds_exact496,g06_frozen_read_test_ranges_over_only_actual_mode_sensitive_binders499]

theorem g06_original_frozen_endpoints_supply_deep_head_without_checked_center_row499
    (s : Yulang.GeneralDeclarativeI65.State) (capture : Nat → Capture) (a : Capture) (p : Pattern)
    (yes : checkG06WholeEndpointHead499 s.current.ordinary
      (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.current).constructors
      (GeneralSourceMetadataRows291.interpretation s.current.environment.source.snapshot)
       capture a p = true) :
    DeepHead s capture a p := by
  obtain ⟨bounds,code,compiled,frozen,low,high⟩ :=
    (g06_whole_endpoint_checker_is_exact_without_any_center_equation499 _ _ _ _ _ _).mp yes
  exact DeepHead.ordinary ⟨bounds,code,compiled,.endpoints bounds frozen (.whole low) (.whole high)⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
