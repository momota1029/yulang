import Yulang.GeneralDeclarativeI65I74G10MixedSignedBoundary524
import Yulang.GeneralDeclarativeI65I74IndependentPathReflection473
import Yulang.GeneralDeclarativeI65I74G08OpenReceiptRoundtrip519

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open ObservationAlternatives473 (Positions oldPosition graphOf readNodeAt)
open LiteralVisits473 (GuardedObservationInput Checkpoint readCheck read_checkpoint_guards)
open CandidateTape485

theorem the_actual_named_lower_is_unresolved_in_every_ordinary_observation_table525
    {n : Nat} (pos : Positions n) (j : Fin n) (atNative : oldPosition pos j = .logical 22) :
    graphOf frozenMixedCore521 pos j = .unresolved := by
  have no := no_c519_ordinary_geometry_can_invent_a_source_term_at_this_real_native_lower524 pos j atNative
  simp [graphOf,readNodeAt,no,Bind.bind,Option.bind]

theorem neither_sign_of_the_old_checkpoint_can_cover_the_actual_native_lower525
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (ck : Checkpoint n) :
    readCheck frozenMixedCore521 pos rel (.logical 22) ck = none := by
  cases ran : readCheck frozenMixedCore521 pos rel (.logical 22) ck with
  | none => rfl
  | some value =>
    obtain ⟨closed,atRoot,_⟩ := read_checkpoint_guards ran
    have rootResolved := closed.2.2.2.2.2 ck.which (.nil _)
    exact False.elim (rootResolved (the_actual_named_lower_is_unresolved_in_every_ordinary_observation_table525 pos _ atRoot))

theorem no_old_ordered_root_certificate_even_starts_the_actual_mixed_demand525
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (checks : List (Checkpoint n)) :
    TypedRootSafety482.requestRootCheck frozenMixedProblem521 pos rel checks = false := by
  cases checks with
  | nil => rfl
  | cons ck rest =>
    cases rest with
    | nil =>
      change (decide (readCheck frozenMixedCore521 pos rel (.logical 10) ck = some false) && false) = false
      exact Bool.and_false _
    | cons native remaining =>
      change (decide (readCheck frozenMixedCore521 pos rel (.logical 10) ck = some false) &&
        (decide (readCheck frozenMixedCore521 pos rel (.logical 22) native = some false) &&
          TypedRootSafety482.noRootReturnBool frozenMixedCore521 pos rel [] remaining)) = false
      simp [neither_sign_of_the_old_checkpoint_can_cover_the_actual_native_lower525]

theorem the_old_computed_signed_receipt_fails_before_candidate_paths_on_the_actual_mixed_input525
    {n : Nat} (gd : PreparedDeclarations463.CheckedTable frozenMixedCore521.current)
    (pos : Positions n) (rel : List (Fin n × Fin n))
    (perm : Nat → CandidateVisitKey485 n → Bool) :
    produceOpenSignedReceipt519 frozenMixedProblem521 gd pos rel perm = none := by
  cases ran : produceOpenSignedReceipt519 frozenMixedProblem521 gd pos rel perm with
  | none => rfl
  | some pair =>
    obtain ⟨coords,ck⟩ := pair
    obtain ⟨bits,seen⟩ := any_computed_open_receipt_rechecks_all_original_roots_and_candidate_signs519
      frozenMixedProblem521 gd pos rel perm ran
    unfold readOpenSignedRoster519 at seen
    simp [no_old_ordered_root_certificate_even_starts_the_actual_mixed_demand525] at seen

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
