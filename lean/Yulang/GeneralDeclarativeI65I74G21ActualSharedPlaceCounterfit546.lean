import Yulang.GeneralDeclarativeI65I74G21SharedPlaceCounterfit546
import Yulang.GeneralDeclarativeI65I74G21ActualSharedPlaceFixtures546

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (Fits)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def sharedFreeRowsQuery : SourceQuery := (.var 19,.var 27)

theorem the_two_compatible_shared_codes_are_anchored_in_the_original_seed :
    ∀ k ∈ [realCapture,actualSecondCompatibleCapture], ∀ v, actualSharedFixtureCode k = some v →
      encodeActualFiniteArrow actualFiniteInt v.meaning =
        authoredCanonicalValue540 fixedCaptureSeed.assignment k.before := by
  intro k hk v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl
  · have e : actualSharedFirstCode = v := Option.some.inj hv
    subst v
    rfl
  · have e : actualSharedFirstCode = v := Option.some.inj hv
    subst v
    rfl

theorem a_refuted_query_with_both_captures_at_one_place_returns_an_actual_original_countermodel :
    ∃ m, materializeOriginalSharedCounterfit (samePlaceSource actualSecondCompatibleCapture)
      fixedCaptureSeed actualSharedFixtureCode compatibleSharedTable sharedFreeRowsQuery = some m ∧
      ScopedFit (samePlaceSource actualSecondCompatibleCapture) fixedCaptureSeed m ∧
      m.nativeSyntax = fixedCaptureSeed.nativeSyntax ∧ ¬ sourceQueryHolds sharedFreeRowsQuery m := by
  obtain ⟨read,cap⟩ := actual_two_compatible_captures_constrain_distinct_free_rows_at_one_place
  have verdict : checkOriginalSamePlaceAnswer (samePlaceSource actualSecondCompatibleCapture)
      actualSharedFixtureCode compatibleSharedTable sharedFreeRowsQuery = some .refuted := by decide
  obtain ⟨out,computed⟩ := every_refuted_shared_place_query_materializes_an_original_candidate
    fixedCaptureSeed read actualSharedFixtureCode verdict
  have seed : Fits (retainedValueSeedFrame543 (samePlaceSource actualSecondCompatibleCapture)
      [actualRetainedSourceAtom543]) fixedCaptureSeed :=
    actual_old_native_seed_conditions_do_not_set_the_new_free_rows goodOriginalRows
  exact ⟨out,computed,a_shared_place_counterfit_preserves_original_values_and_native_syntax
    read actualFiniteInt (fun a b _ => Subsingleton.elim a b) actualSharedFixtureCode
    the_two_compatible_shared_codes_are_anchored_in_the_original_seed cap seed computed⟩

theorem incompatible_actual_captures_do_not_emit_a_fake_counterfit :
    materializeOriginalSharedCounterfit (samePlaceSource actualSecondSharedCapture) originalBundleSeed
      actualSharedFixtureCode twoCapturedEffectTable sharedFreeRowsQuery = none := rfl

end Yulang.G21OriginalKind535.FixedEffect545
