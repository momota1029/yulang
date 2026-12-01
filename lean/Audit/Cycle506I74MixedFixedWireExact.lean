import Yulang.GeneralDeclarativeI65I74ProjectionPinnedMixed506
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 20000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.Fixture506
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498
open G06Scope498.Fixture500

private def wires506 (f : Nat) : List G06HeadWire499 :=
  [.ordinary (.direct (.particular 2)),.native 3 4 f]

private def sharedCenterHead506 : List Pattern :=
  [.record 20 (.var 106) (.var 8),nativeHead500]

private def sharedFallback506 (n : Nat) : Capture :=
  if n=106 then ⟨107,4,109⟩ else capture500 n

private def legacy506 (ps : List Pattern) (f : Nat) (fallback : Nat → Capture) : Bool :=
  let p := example500 .none
  (readFixedMixedCapture505 p.old.state.core p.old.root.demand.arguments ps (wires506 f) fallback).isSome

private def projected506 (alter : Perturbation500) (ps : List Pattern) (f : Nat)
    (fallback : Nat → Capture) : Bool :=
  let p := example500 alter
  (readProjectionPinnedFixedMixed506 p.old.state.core p.old.root.demand.arguments ps
     (wires506 f) fallback).isSome

theorem fixed_original_mixed_fixture_replays_and_wrong_source_or_fuel_stays_false506 :
    projected506 .none declaration500.head 40 capture500 = true ∧
    projected506 .issuer declaration500.head 40 capture500 = false ∧
    projected506 .cross declaration500.head 40 capture500 = false ∧
    projected506 .none declaration500.head 0 capture500 = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- A variant of the real C500 fixed-wire fixture shares binder 106 with
the ordinary whole equation. Same retained source state and origin slots;
the audit alters the fixed supplied head pattern, not the real roster. -/
theorem center_overlap_needs_retention_not_a_whole_binder_exclusion506 :
    legacy506 sharedCenterHead506 40 sharedFallback506 = false ∧
      projected506 .none sharedCenterHead506 40 sharedFallback506 = true ∧
      projected506 .none sharedCenterHead506 40 capture500 = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private def pinnedRow506 (lo hi : Option Nat) : Bool :=
  let p := example500 .none
  let ls : List GeneralDeclarativeI65.Binding := [.row 106 (.var 101) (.var 111)]
  (readPinnedBinder506 p.old.state.core ls
    (fun upper n => if n=106 then (if upper then hi else lo) else none)
    sharedFallback506 106).isSome

theorem ipsis_native_row_support_distinguishes_the_two_pinned_ends506 :
    pinnedRow506 (some 107) none = true ∧ pinnedRow506 none (some 109) = true ∧
    pinnedRow506 (some 109) none = false ∧ pinnedRow506 none (some 107) = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms bounded_original_native_replay_keeps_every_ordered_leaf506
#print axioms original_native_bool_accepts_at_pattern_bound506
#print axioms ordinary_mixed_part_is_fixed_by_all_ordinary_projections506
#print axioms old_mixed_acceptance_splits_with_the_same_capture506
#print axioms old_mixed_acceptance_recombines_from_its_two_phases506
#print axioms native_table_preserves_the_ordinary_checker_on_disjoint_binders506
#print axioms separated_mixed_producer_is_exact_with_an_accepted_ordinary_fallback506
#print axioms read_pinned_end_returns_only_original_checks_and_the_pinned_key506
#print axioms any_valid_compatible_key_in_old_support_makes_the_end_read_succeed506
#print axioms read_pinned_binder_preserves_sources_center_and_pins506
#print axioms compatible_native_sources_make_the_named_binder_read_succeed506
#print axioms read_pinned_table_recovers_every_named_binder506
#print axioms read_pinned_native_table_supplies_every_original_leaf_and_preserves_requested_endpoints506
#print axioms factored_pinned_table_search_is_exact_for_all_original_ordered_leaves506
#print axioms agreeing_captures_respect_the_pins_from_old_ordinary_lookups506
#print axioms pinned_native_selection_preserves_all_old_ordinary_projections506
#print axioms projection_pinned_mixed_success_has_exact_original_check_and_agrees506
#print axioms projection_pinned_mixed_is_exact_for_compatible_old_captures506
#print axioms fixed_original_mixed_fixture_replays_and_wrong_source_or_fuel_stays_false506
#print axioms center_overlap_needs_retention_not_a_whole_binder_exclusion506
#print axioms ipsis_native_row_support_distinguishes_the_two_pinned_ends506

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.Fixture506
