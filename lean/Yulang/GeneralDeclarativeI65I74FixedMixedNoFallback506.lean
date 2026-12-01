import Yulang.GeneralDeclarativeI65I74MixedOrdinaryForcedKeys506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498

/-- Choose a free center from the lower key. If a fixed equation reads this
binder's center, use that equation's key instead. Neither choice is a language verdict. -/
def captureFromForcedOrdinaryClaims506 (claims : List OrdinaryKeyClaim506) (n : Nat) : Capture :=
  let c := captureFromOrdinaryClaims506 claims n
  if (n,.actual) ∈ claims.map Prod.fst then c else ⟨c.lower,c.lower,c.upper⟩

theorem ordinary_forced_capture_reproduces_every_consistent_claim506
    (claims : List OrdinaryKeyClaim506) (old : Nat → Capture)
    (consistent : ∀ t ∈ claims, t.2 = byMode (old t.1.1) t.1.2) :
    CaptureAgree506 old (captureFromForcedOrdinaryClaims506 claims) (claims.map Prod.fst) := by
  intro q present
  have key := (a_consistent_claim_is_read_at_its_exact_projection506 claims old q present consistent).symm
  rcases q with ⟨n,m⟩
  cases m with
  | actual => simpa [captureFromForcedOrdinaryClaims506,present] using key
  | lower =>
    by_cases h : (n,.actual) ∈ claims.map Prod.fst <;>
      simpa [captureFromForcedOrdinaryClaims506,h,byMode] using key
  | upper =>
    by_cases h : (n,.actual) ∈ claims.map Prod.fst <;>
      simpa [captureFromForcedOrdinaryClaims506,h,byMode] using key

theorem an_unforced_center_is_its_recovered_lower_key506
    (claims : List OrdinaryKeyClaim506) (n : Nat) (no : (n,.actual) ∉ claims.map Prod.fst) :
    (captureFromForcedOrdinaryClaims506 claims n).center =
      (captureFromForcedOrdinaryClaims506 claims n).lower := by
  simp [captureFromForcedOrdinaryClaims506,no]

/-- Fixed ordered original wires, original origin checks and original fuels.
Recover the forced ordinary keys; search only independent native ends. Recheck
the complete old checker exactly once before returning a positive certificate. -/
def readFixedMixedWithoutFallback506 (s : GeneralDeclarativeI65.State)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499) :
    Option (VerifiedFixedMixedCapture505 s as ps ws) := do
  let claims ← collectMixedForcedOrdinaryClaims506 s as ps ws
  let leaves ← collectMixedExactFuelLeaves506 s as ps ws
  let fallback := captureFromForcedOrdinaryClaims506 claims
  let pins := pinsFromOrdinaryLookups506 (claims.map Prod.fst) fallback
  let table ← readPinnedBinderTable506 s leaves pins fallback
  let c := captureWithOrdinaryFallback505 table fallback
  if good : checkG06MixedHeadList499 s c as ps ws = true
  then some ⟨c,good⟩ else none

/-- For every original state, ordered argument/pattern list, and fixed wire
list (including structural and endpoint ordinary wires), acceptance is exactly
existence of one capture accepted by the complete old checker. No supplied
ordinary fallback, bound on fuel, or source semantic premise is required. -/
theorem fixed_mixed_search_has_exact_original_feasibility_without_any_fallback506
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499) :
    (readFixedMixedWithoutFallback506 s as ps ws).isSome = true ↔
      ∃ c, checkG06MixedHeadList499 s c as ps ws = true := by
  constructor
  · intro yes
    cases run : readFixedMixedWithoutFallback506 s as ps ws with
    | none => simp [run] at yes
    | some proof => exact ⟨proof.capture,proof.passed⟩
  · rintro ⟨old,passed⟩
    rw [old_mixed_bool_equals_ordinary_and_exact_fuel_native_leaves506] at passed
    cases readLeaves : collectMixedExactFuelLeaves506 s as ps ws with
    | none => simp [readLeaves] at passed
    | some leaves =>
      rw [readLeaves,Bool.and_eq_true_iff] at passed
      obtain ⟨collected,frozen⟩ := mixed_ordinary_success_recovers_all_forced_keys_and_all_frozen_bounds506
        s old as ps ws passed.1
      let shape := mixedOrdinaryForcedShape506 s as ps ws
      let claims : List OrdinaryKeyClaim506 := shape.1.map (fun q => (q,byMode (old q.1) q.2))
      let fallback := captureFromForcedOrdinaryClaims506 claims
      let pins := pinsFromOrdinaryLookups506 (claims.map Prod.fst) fallback
      have domain : claims.map Prod.fst = shape.1 := by simp [claims,List.map_map,Function.comp_def]
      have consistent : ∀ t ∈ claims, t.2 = byMode (old t.1.1) t.1.2 := by
        intro t present
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp present
        rfl
      have forced := ordinary_forced_capture_reproduces_every_consistent_claim506 claims old consistent
      have native := (original_native_leaf_checks_iff_all_original_binding_sources506 s old leaves).mp passed.2
      have respects := agreeing_captures_respect_the_pins_from_old_ordinary_lookups506 (leaves:=leaves) forced
      have readSome := (factored_pinned_table_search_is_exact_for_all_original_ordered_leaves506
        s leaves pins fallback).mpr ⟨old,native,respects⟩
      cases chosen : readPinnedBinderTable506 s leaves pins fallback with
      | none => simp [chosen] at readSome
      | some table =>
        let new := captureWithOrdinaryFallback505 table fallback
        have cert := read_pinned_native_table_supplies_every_original_leaf_and_preserves_requested_endpoints506 chosen
        have pinsMatch := pinned_native_selection_preserves_all_old_ordinary_projections506 chosen
        have agree : CaptureAgree506 old new shape.1 := by
          intro q seen
          have claimKey : q ∈ claims.map Prod.fst := by rw [domain]; exact seen
          exact (forced q claimKey).trans ((pinsMatch q claimKey).symm)
        have stableFrozen : ∀ n ∈ shape.2, checkG06FrozenArgument499 s.current.ordinary (new n) = true := by
          intro n used
          have h := frozen n used
          have lo : (old n).lower = (new n).lower := agree (n,.lower) h.2.1
          have hi : (old n).upper = (new n).upper := agree (n,.upper) h.2.2
          by_cases known : (n,.actual) ∈ shape.1
          · have ce : (old n).center = (new n).center := agree (n,.actual) known
            have same : new n = old n := by
              change Capture.mk (new n).lower (new n).center (new n).upper = _
              rw [←lo,←ce,←hi]
            rw [same]
            exact h.1
          · have no : (n,.actual) ∉ claims.map Prod.fst := by rw [domain]; exact known
            have inClaims : (n,.lower) ∈ claims.map Prod.fst := by rw [domain]; exact h.2.1
            have flo : (old n).lower = (fallback n).lower := forced (n,.lower) inClaims
            have ce : (new n).center = (old n).lower :=
              (cert.2.2.1 n).trans ((an_unforced_center_is_its_recovered_lower_key506 claims n no).trans flo.symm)
            have reset : new n = ⟨(old n).lower,(old n).lower,(old n).upper⟩ := by
              change Capture.mk (new n).lower (new n).center (new n).upper = _
              rw [←lo,ce,←hi]
            rw [reset]
            exact old_frozen_argument_remains_valid_with_lower_as_center506 s.current.ordinary (old n) h.1
        have ord := original_mixed_ordinary_checks_follow_preserved_forced_keys_and_frozen_tests506
          s old new as ps ws passed.1 agree stableFrozen
        have accepts : checkG06MixedHeadList499 s new as ps ws = true := by
          rw [old_mixed_bool_equals_ordinary_and_exact_fuel_native_leaves506,readLeaves]
          exact Bool.and_eq_true_iff.mpr ⟨ord,
            (original_native_leaf_checks_iff_all_original_binding_sources506 s new leaves).mpr cert.1⟩
        have readOrd : collectMixedForcedOrdinaryClaims506 s as ps ws = some claims := collected
        have tableRead : readPinnedBinderTable506 s leaves
            (pinsFromOrdinaryLookups506 (claims.map Prod.fst) (captureFromForcedOrdinaryClaims506 claims))
            (captureFromForcedOrdinaryClaims506 claims) = some table := chosen
        have oldCheck : checkG06MixedHeadList499 s
            (captureWithOrdinaryFallback505 table (captureFromForcedOrdinaryClaims506 claims)) as ps ws = true := accepts
        simp [readFixedMixedWithoutFallback506,readOrd,readLeaves,tableRead,oldCheck,Bind.bind,Option.bind]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
