import Yulang.GeneralDeclarativeI65I74NativeCaptureEnumeration504
import Yulang.GeneralDeclarativeI65I74G06NativeDeepExact499

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessModeCoverage357 (pattern_exact)
open RetainedFull445 (read_use_reconstructs_exact_placement445)
open G06Scope498

/-- Uniform explicit replay fuel from the written pattern, with exact ordered
bindings retained even where a binder name is repeated. -/
theorem exact_native_deep_read_replays_with_pattern_fuel504
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found) :
    ∀ f : Nat, 2*nativePatternMass504 p+2 ≤ f →
      ∃ actual : DeepRead s capture ctx p lo hi found,
        replayG06Deep499 s capture f ctx p lo hi = some ⟨found,actual⟩ := by
  apply DeepRead.rec
    (motive_1 := fun ctx p lo hi found _ =>
      ∀ f : Nat, 2*nativePatternMass504 p+2 ≤ f → ∃ actual : DeepRead s capture ctx p lo hi found,
        replayG06Deep499 s capture f ctx p lo hi = some ⟨found,actual⟩)
    (motive_2 := fun ctx params ps lo hi found _ =>
      ∀ f : Nat, 2*nativePatternListMass504 ps+2 ≤ f → ∃ actual : DeepArguments s capture ctx params ps lo hi found,
        replayG06DeepArgs499 s capture f ctx params ps lo hi = some ⟨found,actual⟩)
    (motive_3 := fun ctx param pat lo hi found _ =>
      ∀ f : Nat, 2*nativePatternMass504 pat+3 ≤ f → ∃ actual : DeepArgument s capture ctx param pat lo hi found,
        replayG06DeepArg499 s capture f ctx param pat lo hi = some ⟨found,actual⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro n l h ctx fact f positive
    cases f with
    | zero => omega
    | succ f =>
      have yes := (g06_native_value_has_exact_four_ordinary_atoms499 s _ _ _).mpr fact
      simp only [replayG06Deep499,dite_eq_left yes]
      exact ⟨_,rfl⟩
  · intro ctx ls hs found key ps params use fromUses mode child run f valid
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨actual,finished⟩ := run f (by simp [nativePatternMass504] at valid <;> omega)
      simp only [replayG06Deep499, read_use_reconstructs_exact_placement445 use,Bind.bind,Option.bind]
      split
      · split
        · rename_i impossible
          rw [fromUses] at impossible
          cases impossible
        · rename_i seen exactUse
          have same := Option.some.inj (exactUse.symm.trans fromUses)
          subst seen
          simp only [dite_eq_left mode,finished]
          exact ⟨_,rfl⟩
      · rename_i impossible
        simp at impossible
  · intro ctx f positive
    cases f with
    | zero => omega
    | succ f => exact ⟨.nil,rfl⟩
  · intro ctx param pat aa bb current params ps ls hs later a b runL runR f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,hl⟩ := runL f (by simp [nativePatternListMass504] at enough <;> omega)
      obtain ⟨_,hr⟩ := runR f (by simp [nativePatternListMass504] at enough <;> omega)
      simp only [replayG06DeepArgs499,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat lo hi found next run f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,actual⟩ := run f (by omega)
      simp only [replayG06DeepArg499,actual,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat hi lo found next run f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,actual⟩ := run f (by omega)
      simp only [replayG06DeepArg499,actual,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat left right a b first last runL runR f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,hl⟩ := runL f (by omega)
      obtain ⟨_,hr⟩ := runR f (by omega)
      simp only [replayG06DeepArg499,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro pat ctx a b cover f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (pattern_exact ..).mpr cover
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx lo hi read f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr read
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx hi lo read f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr read
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx a b first last f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := And.intro ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr first)
        ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr last)
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro pat ctx a b cover f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (pattern_exact ..).mpr cover
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩


/-- Exhausts the finite original atom names, with a single capture lookup for
each original binder. No assignment is built for the candidate body. -/
def someOriginalNativeDeepRead504 (s : GeneralDeclarativeI65.State) (ctx : Bool)
    (p : Pattern) (lo hi : Endpoint Nat) : Bool :=
  (nativeCaptureTables504 (nativeCaptureOptions504 s) (nativePatternBinders504 p)).any
    (fun table => checkG06Deep499 s (captureFromNativeTable504 table) (2*nativePatternMass504 p+2) ctx p lo hi)

theorem some_original_native_deep_read_is_exact504
    (s : GeneralDeclarativeI65.State) (ctx : Bool)
    (p : Pattern) (lo hi : Endpoint Nat) :
    someOriginalNativeDeepRead504 s ctx p lo hi = true ↔
      ∃ capture found, Nonempty (DeepRead s capture ctx p lo hi found) := by
  unfold someOriginalNativeDeepRead504
  rw [List.any_eq_true]
  constructor
  · rintro ⟨table,_,yes⟩
    obtain ⟨found,read⟩ := checked_g06_native_deep_retains_exact_model_free_binding499 yes
    exact ⟨captureFromNativeTable504 table,found,read⟩
  · rintro ⟨cap,found,read⟩
    obtain ⟨table,there,⟨exactRead⟩⟩ :=
      native_read_existence_reduces_to_a_finite_capture_table504.mp ⟨cap,read⟩
    obtain ⟨_,ran⟩ := exact_native_deep_read_replays_with_pattern_fuel504 exactRead _ (Nat.le_refl _)
    exact ⟨table,there,by simp [checkG06Deep499,ran]⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
