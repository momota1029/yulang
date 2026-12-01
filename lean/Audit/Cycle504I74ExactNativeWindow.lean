import Yulang.GeneralDeclarativeI65I74ExactNativeWindowScope504
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ExactNativeFixture504
open GeneralDeclarativeI65 (Origin DeepHead)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open CommonRecursiveNominalIntervals (Endpoint)
open CommonRoleOutermostResolver (All₂)
open NativeCenter503 (point503 fixedModes503)
open G06Scope498

private def repeated504 : Pattern := .app 10 [.var 701]
private def original504 : Declaration := ⟨85,7,[repeated504],[],[],[]⟩
private def bundle504 : InputBundle :=
  let rows : List Row := [⟨10,some ⟨[.type],10⟩,.invariant⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,1,[]⟩]⟩,[original504]⟩

private def e (n : Nat) : Endpoint Nat := .ordinary (.var n)
private def app (n : Nat) : Endpoint Nat := .nominal 10 [.inl (.point (e n))]
private def atom (n : Nat) : PresenceNormalForm.Atom Nat := .tyLe (.var n) (.var n)
private def prepared504 : Option GeneralDeclarativeI65.State := do
  let compiled ← compile fixedModes503
  let source ← GeneralSourceMetadataBareBundle291.compile bundle504
  let env : Environment := ⟨0,0,0,fixedModes503,compiled,source⟩
  pure ⟨⟨env,⟨⟨[atom 3,atom 4],[]⟩,[]⟩,[]⟩,
     List.replicate 10 [] ++ [[⟨.value,.invariant⟩]],[],[]⟩

private def s : GeneralDeclarativeI65.State := prepared504.get (by decide +kernel)

/-- Each of the two invariant subreads separately succeeds, and their
parent shapes agree, but a shared binder cannot choose names a second time. -/
theorem repeated_binder_is_not_two_independent_capture_choices504 :
    nativeHeadShape504 s repeated504 (app 3) (app 4) = true ∧
    someOriginalNativeDeepRead504 s false (.var 701) (e 3) (e 3) = true ∧
    someOriginalNativeDeepRead504 s false (.var 701) (e 4) (e 4) = true ∧
    someOriginalNativeDeepRead504 s false repeated504 (app 3) (app 4) = false := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem exact_native_scan_does_not_hide_the_real_c503_match504 :
    anyDeepCompatibleNativeWindow504 NativeCenter503.realProblem503.old.state.core
      point503 NativeCenter503.head503 = true := by
  decide +kernel

#print axioms original_native_read_can_change_capture_when_all_its_same_bindings_are_preserved504
#print axioms bounded_native_capture_uses_only_original_finite_atoms504
#print axioms every_actual_native_read_has_the_same_read_with_finitely_supported_endpoints504
#print axioms every_native_leaf_binder_occurs_in_the_actual_pattern504
#print axioms native_read_existence_reduces_to_a_finite_capture_table504
#print axioms exact_native_deep_read_replays_with_pattern_fuel504
#print axioms some_original_native_deep_read_is_exact504
#print axioms exact_native_window_scan_reflects_original_deep_availability504
#print axioms a_negative_exact_window_scan_excludes_every_original_declared_read504
#print axioms negative_shape_scan_implies_negative_exact_native_scan504
#print axioms exact_native_exclusion_preserves_the_original_cell504
#print axioms exact_native_exclusion_is_a_semantic_source_scope504
#print axioms exact_native_exclusion_supplies_original_G06_and_G05_meaning504
#print axioms repeated_binder_is_not_two_independent_capture_choices504
#print axioms exact_native_scan_does_not_hide_the_real_c503_match504

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ExactNativeFixture504
