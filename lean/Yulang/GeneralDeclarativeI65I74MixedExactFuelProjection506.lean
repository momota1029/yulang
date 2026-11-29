import Yulang.GeneralDeclarativeI65I74MixedExactFuelSplit506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498

/-- No substitute fuel is used. Each given old wire decides which original
source leaves can be read, and the original whole checker is replayed once. -/
def readExactFuelProjectedMixed506 (s : GeneralDeclarativeI65.State)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (fallback : Nat → Capture) : Option (VerifiedFixedMixedCapture505 s as ps ws) := do
  let leaves ← collectMixedExactFuelLeaves506 s as ps ws
  let pins := pinsFromOrdinaryLookups506 (ordinaryMixedLookups506 s as ps ws) fallback
  let table ← readPinnedBinderTable506 s leaves pins fallback
  let c := captureWithOrdinaryFallback505 table fallback
  if yes : checkG06MixedHeadList499 s c as ps ws = true
  then some ⟨c,yes⟩ else none

theorem exact_fuel_projected_selection_is_a_real_old_check_and_preserves_projection506
    {s : GeneralDeclarativeI65.State} {as : List Capture} {ps : List Pattern}
    {ws : List G06HeadWire499} {fallback : Nat → Capture} {r : VerifiedFixedMixedCapture505 s as ps ws}
    (run : readExactFuelProjectedMixed506 s as ps ws fallback = some r) :
    checkG06MixedHeadList499 s r.capture as ps ws = true ∧
      CaptureAgree506 r.capture fallback (ordinaryMixedLookups506 s as ps ws) := by
  refine ⟨r.passed,?_⟩
  unfold readExactFuelProjectedMixed506 at run
  obtain ⟨ls,_,next⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨table,read,next⟩ := Option.bind_eq_some_iff.mp next
  dsimp only at next read
  split at next
  · have eq := Option.some.inj next
    rw [←eq]
    exact pinned_native_selection_preserves_all_old_ordinary_projections506 read
  · contradiction

/-- Pointwise exact for any fixed original ordered mixed wires and supplied
ordinary projection signature. No assumption on the old input fuel. -/
theorem exact_fuel_projected_mixed_selection_iff_original_compatible_capture506
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (ws : List G06HeadWire499) (fallback : Nat → Capture) :
    (readExactFuelProjectedMixed506 s as ps ws fallback).isSome = true ↔
      ∃ c, checkG06MixedHeadList499 s c as ps ws = true ∧
        CaptureAgree506 c fallback (ordinaryMixedLookups506 s as ps ws) := by
  constructor
  · intro yes
    cases h : readExactFuelProjectedMixed506 s as ps ws fallback with
    | none => simp [h] at yes
    | some r =>
      exact ⟨r.capture,exact_fuel_projected_selection_is_a_real_old_check_and_preserves_projection506 h⟩
  · rintro ⟨c,accepted,agrees⟩
    rw [old_mixed_bool_equals_ordinary_and_exact_fuel_native_leaves506] at accepted
    cases seen : collectMixedExactFuelLeaves506 s as ps ws with
    | none => simp [seen] at accepted
    | some bs =>
      rw [seen,Bool.and_eq_true_iff] at accepted
      let pins := pinsFromOrdinaryLookups506 (ordinaryMixedLookups506 s as ps ws) fallback
      have binders := (original_native_leaf_checks_iff_all_original_binding_sources506 s c bs).mp accepted.2
      have compatible := agreeing_captures_respect_the_pins_from_old_ordinary_lookups506 (leaves:=bs) agrees
      have canRead := (factored_pinned_table_search_is_exact_for_all_original_ordered_leaves506
        s bs pins fallback).mpr ⟨c,binders,compatible⟩
      cases read : readPinnedBinderTable506 s bs pins fallback with
      | none => simp [read] at canRead
      | some table =>
        let new := captureWithOrdinaryFallback505 table fallback
        have facts := read_pinned_native_table_supplies_every_original_leaf_and_preserves_requested_endpoints506 read
        have preserved := pinned_native_selection_preserves_all_old_ordinary_projections506 read
        have ordinaryNew := ordinary_mixed_part_is_fixed_by_all_ordinary_projections506 s new fallback
          as ps ws preserved
        have ordinaryOld := ordinary_mixed_part_is_fixed_by_all_ordinary_projections506 s c fallback
          as ps ws agrees
        have both : checkOrdinaryPartOfMixed506 s new as ps ws = true ∧
            checkOriginalMixedNativeLeaves506 s new bs = true :=
          ⟨ordinaryNew.trans (ordinaryOld.symm.trans accepted.1),
           (original_native_leaf_checks_iff_all_original_binding_sources506 s new bs).mpr facts.1⟩
        have check : checkG06MixedHeadList499 s new as ps ws = true := by
          rw [old_mixed_bool_equals_ordinary_and_exact_fuel_native_leaves506,seen]
          exact Bool.and_eq_true_iff.mpr both
        simp [readExactFuelProjectedMixed506,seen,show
          readPinnedBinderTable506 s bs
            (pinsFromOrdinaryLookups506 (ordinaryMixedLookups506 s as ps ws) fallback) fallback =
              some table from read,show checkG06MixedHeadList499 s
                (captureWithOrdinaryFallback505 table fallback) as ps ws = true from check,
          Bind.bind,Option.bind]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
