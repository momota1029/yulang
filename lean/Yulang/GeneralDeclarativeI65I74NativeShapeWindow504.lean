import Yulang.GeneralDeclarativeI65I74NativeDeepShape504
import Yulang.GeneralDeclarativeI65I74OrdinarySourceClash504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Origin ModeWindow)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

def checkShapeCompatibleNativePair504 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) (i j : Nat) : Bool :=
  checkG06ModeWindow499 s a p i j &&
    match readG06NativeSourcePair499 s a p i j with
    | none => false
    | some (lo,hi) => nativeHeadShape504 s (normalize p) lo.endpoint hi.endpoint

def anyShapeCompatibleNativeWindow504 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) : Bool :=
  let slots := List.range s.origins.length
  slots.any fun i => slots.any fun j => checkShapeCompatibleNativePair504 s a p i j

private theorem picked_origin_indices_are_in_range504 {s : GeneralDeclarativeI65.State}
    {a : Capture} {p : Pattern} {i j : Nat} {lo hi : Origin}
    (read : readG06NativeSourcePair499 s a p i j = some (lo,hi)) :
    i < s.origins.length ∧ j < s.origins.length := by
  unfold readG06NativeSourcePair499 at read
  change (s.origins[i]?.bind fun l => s.origins[j]?.bind fun h =>
    if checkG06NativeEndpoints499 a s p l h then some (l,h) else none) = some (lo,hi) at read
  obtain ⟨x,first,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨y,last,_⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨(List.getElem?_eq_some_iff.mp first).1,(List.getElem?_eq_some_iff.mp last).1⟩

theorem compatible_window_scan_reflects_an_original_mode_window_with_shape504
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) :
    anyShapeCompatibleNativeWindow504 s a p = true ↔
      ∃ window : ModeWindow s a p,
        nativeHeadShape504 s (normalize p) window.lower.endpoint window.upper.endpoint = true := by
  simp only [anyShapeCompatibleNativeWindow504,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,_,j,_,yes⟩
    obtain ⟨checked,hShape⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨w,reads⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 s a p i j checked
    exact ⟨w,by simpa [checkShapeCompatibleNativePair504,reads] using hShape⟩
  · rintro ⟨w,hShape⟩
    obtain ⟨i,j,read,mode⟩ := every_original_g06_mode_window_has_exact_indexed_replay499 w
    have within := picked_origin_indices_are_in_range504 read
    exact ⟨i,within.1,j,within.2,by simp [checkShapeCompatibleNativePair504,read,mode,hShape]⟩

theorem no_compatible_window_rules_out_all_actual_native_reads504
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern}
    (failure : anyShapeCompatibleNativeWindow504 s a p = false)
    (capture : Nat → Capture) (w : ModeWindow s a p) (bindings : List Binding)
    (deep : DeepRead s capture false (normalize p) w.lower.endpoint w.upper.endpoint bindings) : False := by
  have ok : nativeHeadShape504 s (normalize p) w.lower.endpoint w.upper.endpoint = true :=
    every_native_deep_read_passes_the_bounded_shape_test504 deep _ (Nat.le_refl _)
  have verified := (compatible_window_scan_reflects_an_original_mode_window_with_shape504 ..).mpr ⟨w,ok⟩
  rw [failure] at verified
  contradiction

theorem a_state_without_a_native_window_cannot_have_a_shape_compatible_one504
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern}
    (none : anyAuthorisedNativeWindow504 s a p = false) :
    anyShapeCompatibleNativeWindow504 s a p = false := by
  cases h : anyShapeCompatibleNativeWindow504 s a p with
  | false => rfl
  | true =>
    obtain ⟨w,_⟩ := (compatible_window_scan_reflects_an_original_mode_window_with_shape504 ..).mp h
    exact False.elim ((false_native_window_search_excludes_exactly_the_original_window504 ..).mp none ⟨w⟩)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
