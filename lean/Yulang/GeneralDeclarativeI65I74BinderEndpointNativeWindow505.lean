import Yulang.GeneralDeclarativeI65I74NativeBindingReceipt505
import Yulang.GeneralDeclarativeI65I74BinderEndpointAlgorithms505
import Yulang.GeneralDeclarativeI65I74ExactNativeWindowScope504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint)
open G06Scope498

/-- Realize a single ordered receipt instead of enumerating a global
capture table. The Boolean promises only the original head-level read. -/
def checkNativeByBinders505 (s : GeneralDeclarativeI65.State) (ctx : Bool)
    (p : Pattern) (lo hi : Endpoint Nat) : Bool :=
  match collectNativeObligations505 s (2*nativePatternMass504 p+2) ctx p lo hi with
  | none => false
  | some r => checkBinderLocalCapture505 s r.leaves

theorem check_native_by_binders_has_exact_original_meaning505
    (s : GeneralDeclarativeI65.State) (ctx : Bool) (p : Pattern) (lo hi : Endpoint Nat) :
    checkNativeByBinders505 s ctx p lo hi = true ↔
      ∃ capture found, Nonempty (DeepRead s capture ctx p lo hi found) := by
  rw [original_native_head_is_exactly_one_realizable_collected_receipt505 s ctx p lo hi]
  cases h : collectNativeObligations505 s (2*nativePatternMass504 p+2) ctx p lo hi with
  | none => simp [checkNativeByBinders505,h]
  | some r => simpa [checkNativeByBinders505,h] using
      (check_binder_local_capture_is_exact_on_every_ordered_leaf_list505 s r.leaves)

theorem binder_local_native_result_equals_exhaustive_c504_replay505
    (s : GeneralDeclarativeI65.State) (ctx : Bool) (p : Pattern) (lo hi : Endpoint Nat) :
    checkNativeByBinders505 s ctx p lo hi = someOriginalNativeDeepRead504 s ctx p lo hi := by
  apply Bool.eq_iff_iff.mpr
  exact (check_native_by_binders_has_exact_original_meaning505 ..).trans
    (some_original_native_deep_read_is_exact504 ..).symm

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open CommonRecursiveNominalIntervals (Endpoint)
open RetainedFull445 (FullProblem)
open G06Scope498

def checkNativeByBinderEnds505 (s : GeneralDeclarativeI65.State) (ctx : Bool)
    (p : Pattern) (lo hi : Endpoint Nat) : Bool :=
  match collectNativeObligations505 s (2*nativePatternMass504 p+2) ctx p lo hi with
  | none => false
  | some r => checkBinderEndpointCapture505 s r.leaves

theorem binder_endpoint_native_result_equals_exhaustive_c504_replay505
    (s : GeneralDeclarativeI65.State) (ctx : Bool) (p : Pattern) (lo hi : Endpoint Nat) :
    checkNativeByBinderEnds505 s ctx p lo hi = someOriginalNativeDeepRead504 s ctx p lo hi := by
  rw [←binder_local_native_result_equals_exhaustive_c504_replay505]
  unfold checkNativeByBinderEnds505 checkNativeByBinders505
  split
  · rfl
  · apply binder_endpoint_search_equals_the_paired_search505

def checkBinderEndpointNativePair505 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) (i j : Nat) : Bool :=
  checkG06ModeWindow499 s a p i j &&
    match readG06NativeSourcePair499 s a p i j with
    | none => false
    | some (lo,hi) => checkNativeByBinderEnds505 s false (normalize p) lo.endpoint hi.endpoint

theorem binder_endpoint_native_pair_keeps_exact_original_comparison505
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) (i j : Nat) :
    checkBinderEndpointNativePair505 s a p i j = checkDeepCompatibleNativePair504 s a p i j := by
  unfold checkBinderEndpointNativePair505 checkDeepCompatibleNativePair504
  cases h : readG06NativeSourcePair499 s a p i j with
  | none => rfl
  | some pair =>
    obtain ⟨lo,hi⟩ := pair
    simp only [binder_endpoint_native_result_equals_exhaustive_c504_replay505]

def anyBinderEndpointNativeWindow505 (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) : Bool :=
  let slots := List.range s.origins.length
  slots.any fun i => slots.any fun j => checkBinderEndpointNativePair505 s a p i j

theorem the_compiled_binder_scan_preserves_all_original_windows_exactly505
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) :
    anyBinderEndpointNativeWindow505 s a p = anyDeepCompatibleNativeWindow504 s a p := by
  unfold anyBinderEndpointNativeWindow505 anyDeepCompatibleNativeWindow504
  simp only [binder_endpoint_native_pair_keeps_exact_original_comparison505]

def checkNoActualNativeByBinderEnds505 (p : FullProblem) (key : G06ConflictKey498) : Bool :=
  match readOrdinaryRoot504 p key with
  | none => false
  | some (pat,arg,_) => !anyBinderEndpointNativeWindow505 p.old.state.core arg pat

theorem optimized_native_exclusion_preserves_the_original_selected_cell505
    (p : FullProblem) (key : G06ConflictKey498) :
    checkNoActualNativeByBinderEnds505 p key = checkNoActualNativeOnOriginal504 p key := by
  unfold checkNoActualNativeByBinderEnds505 checkNoActualNativeOnOriginal504
  cases chosen : readOrdinaryRoot504 p key with
  | none => rfl
  | some data =>
    obtain ⟨pat,arg,code⟩ := data
    simp only [the_compiled_binder_scan_preserves_all_original_windows_exactly505]

/-- The faster existential filter may be used in the same exact positive
local interface, without broadening a single old model judgment. -/
theorem the_binder_scan_retains_both_original_model_interfaces505
    {p : FullProblem} (s : SourceLedger502 p) :
    G06ConflictInputExact498 s.backed
      (readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p))
      (SelectedClashWithScope504 s (ExactNativeExclusionOnOriginal504 p)) ∧
    ∀ key token, readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token = true →
      ∀ m, FitsFull p.state m → ∃ d, LocalModelEvidence502 s m key.index key.ordinal d .rigidMismatch := by
  have same : checkNoActualNativeByBinderEnds505 p = checkNoActualNativeOnOriginal504 p :=
    funext (optimized_native_exclusion_preserves_the_original_selected_cell505 p)
  rw [same]
  exact exact_native_exclusion_supplies_original_G06_and_G05_meaning504 s

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
