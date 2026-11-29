import Yulang.GeneralDeclarativeI65I74MixedWireSplit506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498

/-- No observed ordinary binder is mentioned by the collected native leaves. -/
def OrdinaryNativeBindersDisjoint506 (queries : List G06CaptureLookup506)
    (leaves : List GeneralDeclarativeI65.Binding) : Prop :=
  ∀ q ∈ queries, q.1 ∉ leaves.map nativeBindingName504

theorem native_table_preserves_the_ordinary_checker_on_disjoint_binders506
    {s : GeneralDeclarativeI65.State} {leaves : List GeneralDeclarativeI65.Binding}
    {table : List (Nat × Capture)} (read : readOneNativeBinderAssignment505 s leaves = some table)
    (fallback : Nat → Capture) (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (separated : OrdinaryNativeBindersDisjoint506 (ordinaryMixedLookups506 s as ps ws) leaves) :
    checkOrdinaryPartOfMixed506 s (captureWithOrdinaryFallback505 table fallback) as ps ws =
      checkOrdinaryPartOfMixed506 s fallback as ps ws := by
  apply ordinary_mixed_part_is_fixed_by_all_ordinary_projections506
  intro q seen
  have names := chosen_native_table_has_exact_requested_binder_names505 s leaves _ table read
  have miss : q.1 ∉ table.map Prod.fst := by
    rw [names,List.mem_eraseDups]
    exact separated q seen
  rw [capture_falls_back_only_when_the_binder_is_not_selected505 table fallback q.1 miss]

/-- On this separated, fuel-adequate class, the existing factored C505
producer is complete with any fallback satisfying the old ordinary checks. -/
theorem separated_mixed_producer_is_exact_with_an_accepted_ordinary_fallback506
    {s : GeneralDeclarativeI65.State}
    {as : List Capture} {ps : List Pattern} {ws : List G06HeadWire499}
    {tasks : List FixedNativeTask505}
    (found : nativeTasksOfFixedMixedWires505 s as ps ws = some tasks)
    (r : NativeBindingObligations505 s (fun c => FixedNativeBundle505 s c tasks))
    (collect : collectFixedNativeBundle505 s tasks = some r)
    (fallback : Nat → Capture)
    (ordinary : checkOrdinaryPartOfMixed506 s fallback as ps ws = true)
    (separated : OrdinaryNativeBindersDisjoint506 (ordinaryMixedLookups506 s as ps ws) r.leaves)
    (fuel : mixedNativeFuelSufficient506 ps ws) :
    (readFixedMixedCapture505 s as ps ws fallback).isSome = true ↔
      ∃ c, checkG06MixedHeadList499 s c as ps ws = true := by
  constructor
  · intro yes
    cases run : readFixedMixedCapture505 s as ps ws fallback with
    | none => simp [run] at yes
    | some proof => exact ⟨proof.capture,proof.passed⟩
  · rintro ⟨c,yes⟩
    obtain ⟨_,ts,bs,recovered,⟨native⟩⟩ :=
      old_mixed_acceptance_splits_with_the_same_capture506 s c as ps ws yes
    have same := Option.some.inj (found.symm.trans recovered)
    subst ts
    have feasibility := (a_fixed_native_bundle_is_exactly_jointly_capturable505 s tasks).mpr
      ⟨c,bs,⟨native⟩⟩
    obtain ⟨given,checked,table,read,allFallbacks⟩ :=
      a_feasible_fixed_native_phase_has_one_table_for_every_ordinary_fallback505 s tasks feasibility
    have equal := Option.some.inj (collect.symm.trans checked)
    subst given
    have preserved := native_table_preserves_the_ordinary_checker_on_disjoint_binders506 read fallback as ps ws separated
    obtain ⟨d⟩ := allFallbacks fallback
    have recheck := old_mixed_acceptance_recombines_from_its_two_phases506 s
      (captureWithOrdinaryFallback505 table fallback) as ps ws fuel (preserved.trans ordinary)
      tasks r.leaves found d
    rw [failure_of_fixed_mixed_recheck_after_successful_native_phase_is_precisely_the_old_check505
      s as ps ws fallback tasks found r collect table read]
    exact recheck

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
