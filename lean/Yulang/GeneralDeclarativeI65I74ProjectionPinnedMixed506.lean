import Yulang.GeneralDeclarativeI65I74ProjectionPinnedTable506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498

def boundMode506 (upper : Bool) : Mode := if upper then .upper else .lower

def pinsFromOrdinaryLookups506 (qs : List G06CaptureLookup506)
    (fallback : Nat → Capture) : EndpointPins506 :=
  fun upper n =>
    if (n,boundMode506 upper) ∈ qs then some (endpointProjection506 upper (fallback n)) else none

theorem agreeing_captures_respect_the_pins_from_old_ordinary_lookups506
    {leaves : List GeneralDeclarativeI65.Binding} {qs : List G06CaptureLookup506}
    {c fallback : Nat → Capture} (agrees : CaptureAgree506 c fallback qs) :
    NativeCompatiblePins506 leaves (pinsFromOrdinaryLookups506 qs fallback) c := by
  intro n _ upper key pinned
  unfold pinsFromOrdinaryLookups506 at pinned
  split at pinned
  · rename_i seen
    have equal := Option.some.inj pinned
    have h := agrees (n,boundMode506 upper) seen
    cases upper <;> exact h.trans equal
  · contradiction

theorem pinned_native_selection_preserves_all_old_ordinary_projections506
    {s : GeneralDeclarativeI65.State} {leaves : List GeneralDeclarativeI65.Binding}
    {qs : List G06CaptureLookup506} {fallback : Nat → Capture} {table : List (Nat × Capture)}
    (read : readPinnedBinderTable506 s leaves (pinsFromOrdinaryLookups506 qs fallback) fallback =
      some table) :
    CaptureAgree506 (captureWithOrdinaryFallback505 table fallback) fallback qs := by
  let c := captureWithOrdinaryFallback505 table fallback
  have h := read_pinned_native_table_supplies_every_original_leaf_and_preserves_requested_endpoints506 read
  intro q seen
  obtain ⟨n,m⟩ := q
  by_cases used : n ∈ leaves.map nativeBindingName504
  · cases m with
    | actual => exact h.2.2.1 n
    | lower =>
      have pinned : pinsFromOrdinaryLookups506 qs fallback false n = some (fallback n).lower := by
        simp only [pinsFromOrdinaryLookups506,boundMode506,endpointProjection506,Bool.false_eq_true,
          ↓reduceIte,ite_eq_left seen]
      exact h.2.1 n used false _ pinned
    | upper =>
      have pinned : pinsFromOrdinaryLookups506 qs fallback true n = some (fallback n).upper := by
        simp only [pinsFromOrdinaryLookups506,boundMode506,endpointProjection506,↓reduceIte,ite_eq_left seen]
      exact h.2.1 n used true _ pinned
  · have miss : n ∉ table.map Prod.fst := by rw [h.2.2.2,List.mem_eraseDups]; exact used
    exact congrArg (fun cap => byMode cap m)
      (capture_falls_back_only_when_the_binder_is_not_selected505 table fallback n miss)

/-- Keep the lexical keys actually observed by the fixed ordinary wire,
even if the native phase refers to the same names. Recheck the old Bool. -/
def readProjectionPinnedFixedMixed506 (s : GeneralDeclarativeI65.State)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (fallback : Nat → Capture) : Option (VerifiedFixedMixedCapture505 s as ps ws) := do
  let tasks ← nativeTasksOfFixedMixedWires505 s as ps ws
  let receipt ← collectFixedNativeBundle505 s tasks
  let pins := pinsFromOrdinaryLookups506 (ordinaryMixedLookups506 s as ps ws) fallback
  let table ← readPinnedBinderTable506 s receipt.leaves pins fallback
  let c := captureWithOrdinaryFallback505 table fallback
  if yes : checkG06MixedHeadList499 s c as ps ws = true
  then some ⟨c,yes⟩ else none

theorem projection_pinned_mixed_success_has_exact_original_check_and_agrees506
    {s : GeneralDeclarativeI65.State} {as : List Capture} {ps : List Pattern}
    {ws : List G06HeadWire499} {fallback : Nat → Capture} {r : VerifiedFixedMixedCapture505 s as ps ws}
    (read : readProjectionPinnedFixedMixed506 s as ps ws fallback = some r) :
    checkG06MixedHeadList499 s r.capture as ps ws = true ∧
      CaptureAgree506 r.capture fallback (ordinaryMixedLookups506 s as ps ws) := by
  refine ⟨r.passed,?_⟩
  unfold readProjectionPinnedFixedMixed506 at read
  obtain ⟨ts,_,next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨receipt,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨table,picked,next⟩ := Option.bind_eq_some_iff.mp next
  dsimp only at next picked
  split at next
  · rename_i yes
    have eq := Option.some.inj next
    rw [←eq]
    exact pinned_native_selection_preserves_all_old_ordinary_projections506 picked
  · contradiction

/-- The old supplied native fuel must be sufficient. Completeness is exactly
relative to the specified ordinary projections, not to arbitrary ordinary captures. -/
theorem projection_pinned_mixed_is_exact_for_compatible_old_captures506
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (ws : List G06HeadWire499) (fallback : Nat → Capture)
    (fuel : mixedNativeFuelSufficient506 ps ws) :
    (readProjectionPinnedFixedMixed506 s as ps ws fallback).isSome = true ↔
      ∃ c, checkG06MixedHeadList499 s c as ps ws = true ∧
        CaptureAgree506 c fallback (ordinaryMixedLookups506 s as ps ws) := by
  constructor
  · intro yes
    cases h : readProjectionPinnedFixedMixed506 s as ps ws fallback with
    | none => simp [h] at yes
    | some r => exact ⟨r.capture,projection_pinned_mixed_success_has_exact_original_check_and_agrees506 h⟩
  · rintro ⟨c,accepted,agrees⟩
    obtain ⟨ordinary,ts,bs,tasks,⟨native⟩⟩ :=
      old_mixed_acceptance_splits_with_the_same_capture506 s c as ps ws accepted
    obtain ⟨receipt,route,order⟩ := fixed_native_bundle_collects_the_exact_original_leaf_order505 native
    let qs := ordinaryMixedLookups506 s as ps ws
    let pins := pinsFromOrdinaryLookups506 qs fallback
    have source : ∀ b ∈ receipt.leaves, GeneralDeclarativeI65.Binding.Source s c b := by
      rw [order]; exact fixed_native_bundle_keeps_every_original_source_leaf505 native
    have compat := agreeing_captures_respect_the_pins_from_old_ordinary_lookups506
      (leaves:=receipt.leaves) agrees
    have doable := (factored_pinned_table_search_is_exact_for_all_original_ordered_leaves506
      s receipt.leaves pins fallback).mpr ⟨c,source,compat⟩
    cases picked : readPinnedBinderTable506 s receipt.leaves pins fallback with
    | none => simp [picked] at doable
    | some table =>
      let new := captureWithOrdinaryFallback505 table fallback
      have supported := read_pinned_native_table_supplies_every_original_leaf_and_preserves_requested_endpoints506 picked
      have preserved := pinned_native_selection_preserves_all_old_ordinary_projections506 picked
      have testNew := ordinary_mixed_part_is_fixed_by_all_ordinary_projections506 s new fallback as ps ws preserved
      have testOld := ordinary_mixed_part_is_fixed_by_all_ordinary_projections506 s c fallback as ps ws agrees
      have acceptedOrdinary := testNew.trans (testOld.symm.trans ordinary)
      obtain ⟨proof⟩ := receipt.reify new supported.1
      have check := old_mixed_acceptance_recombines_from_its_two_phases506 s new as ps ws fuel
        acceptedOrdinary ts receipt.leaves tasks proof
      simp [readProjectionPinnedFixedMixed506,tasks,route,show
        readPinnedBinderTable506 s receipt.leaves
          (pinsFromOrdinaryLookups506 (ordinaryMixedLookups506 s as ps ws) fallback) fallback = some table
            from picked,show checkG06MixedHeadList499 s
              (captureWithOrdinaryFallback505 table fallback) as ps ws = true from check,
        Bind.bind,Option.bind]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
