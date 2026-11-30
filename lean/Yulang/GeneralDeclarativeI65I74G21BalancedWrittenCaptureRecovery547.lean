import Yulang.GeneralDeclarativeI65I74G21ActualHalfListCoverage547
import Yulang.GeneralDeclarativeI65I74G21AuthoredVisiblePermutation546
import Yulang.GeneralDeclarativeI65I74G21GroundSharedPlaceAnswers546

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open GeneralDeclarativeI65 (State Model)
open Yulang.G21OriginalKind535.SharedPlace546

def recoverBalancedWrittenCaptures (vs : List AuthoredNominal) : Option (List AuthoredNominal) := do
  let written ← readWrittenCaptureHalves vs
  let arranged ← gatherPairs orientKnownHalves written.length written
  pure (arranged.map WrittenCaptureHalf.view)

theorem recoverable_source_is_exactly_balanced_at_each_readable_header
    (vs : List AuthoredNominal) (as : List WrittenCaptureHalf) (read : readWrittenCaptureHalves vs = some as) :
    (∃ zs, recoverBalancedWrittenCaptures vs = some zs) ↔
      ∀ k, headerBalance WrittenCaptureHalf.header WrittenCaptureHalf.isBefore k as = 0 := by
  unfold recoverBalancedWrittenCaptures
  rw [read]
  change (∃ zs, (do let q ← gatherPairs orientKnownHalves as.length as
                    pure (q.map WrittenCaptureHalf.view)) = some zs) ↔ _
  constructor
  · rintro ⟨z,got⟩
    obtain ⟨paired,done,_⟩ := Option.bind_eq_some_iff.mp got
    exact a_successfully_paired_family_has_balanced_headers WrittenCaptureHalf.header WrittenCaptureHalf.isBefore
      orientKnownHalves (fun a b x y h => by
        unfold orientKnownHalves at h
        split at h
        · rename_i same
          split at h
          · cases Option.some.inj h
            exact same
          · cases Option.some.inj h
            exact ⟨same.1.symm,fun z => same.2 z.symm⟩
        · cases h)
      orienting_supported_halves_preserves_their_multiplicity as.length as paired done
  · intro balanced
    obtain ⟨paired,done⟩ := a_balanced_finite_family_of_halves_can_be_paired_by_the_greedy_gatherer
      WrittenCaptureHalf.header WrittenCaptureHalf.isBefore orientKnownHalves
      matchability_of_two_read_halves_is_exactly_one_header_and_two_opposite_roles as.length as
      (Nat.le_refl _) balanced
    exact ⟨paired.map WrittenCaptureHalf.view,by rw [done]; rfl⟩

theorem balanced_source_recovery_preserves_the_exact_multiset_and_feeds_the_existing_parser
    {vs zs : List AuthoredNominal} (got : recoverBalancedWrittenCaptures vs = some zs) :
    vs.Perm zs ∧ (readAnyPlaceCaptured zs).isSome = true := by
  unfold recoverBalancedWrittenCaptures at got
  obtain ⟨written,read,pair⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨arranged,done,cast⟩ := Option.bind_eq_some_iff.mp pair
  cases Option.some.inj cast
  have perm := (reordering_eligible_pairs_preserves_original_entry_multiplicity orientKnownHalves
    orienting_supported_halves_preserves_their_multiplicity written.length written arranged done).map
      WrittenCaptureHalf.view
  rw [the_half_list_reader_preserves_every_original_visible_entry_in_order vs written read] at perm
  exact ⟨perm,every_successfully_reordered_half_list_is_an_actual_supported_source_bundle written arranged done⟩

theorem the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly
    {s : State} {zs : List AuthoredNominal} (got : recoverBalancedWrittenCaptures s.current.visible = some zs)
    (seed m : Model) :
    ScopedFit s seed m ↔ ScopedFit (withWrittenViews s zs) seed m :=
  rescheduling_visible_views_preserves_the_original_models_in_the_same_value_frame s zs
    (fun _ => (balanced_source_recovery_preserves_the_exact_multiset_and_feeds_the_existing_parser got).1.mem_iff)
    seed m

end Yulang.G21OriginalKind535.FixedEffect545
