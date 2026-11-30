import Yulang.GeneralDeclarativeI65I74G18DeepControls532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open WhereAssociated432 (compareWrites432 compare_writes_exact432)

/-- Merely appending stale entries cannot add a release, even when the
receiver, typed output, and offered payload are byte-identical. -/
theorem old_epoch_entries_do_not_add_authority_to_the_current_catalogue532
    (raw : Bool) (now offer : ReleaseRecord532) (live old : List ReleaseRecord532)
    (stale : ∀ a ∈ old, a.epoch ≠ now.epoch) :
    readReleased532 raw (some now) (live ++ old) offer = .reopened ↔
      readReleased532 raw (some now) live offer = .reopened := by
  rw [read_released_exactly_with_original_receipt_and_current_grant532,
    read_released_exactly_with_original_receipt_and_current_grant532]
  constructor
  · rintro ⟨safe,same,hit⟩
    have eq := Option.some.inj same
    subst offer
    rcases List.mem_append.mp hit with present | expired
    · exact ⟨safe,rfl,present⟩
    · exact (stale now expired rfl).elim
  · rintro ⟨safe,same,hit⟩
    exact ⟨safe,same,List.mem_append_left _ hit⟩

theorem same_public_revision_alone_does_not_authorize_a_reordered_retention532
    (raw : Bool) (now stale : ReleaseRecord532)
    (rows : stale.epoch.retained ≠ now.epoch.retained) :
    readReleased532 raw (some now) [stale] now ≠ .reopened := by
  intro passed
  have hit := ((read_released_exactly_with_original_receipt_and_current_grant532 ..).mp passed).2.2
  exact rows (congrArg (fun a : ReleaseRecord532 => a.epoch.retained) (List.mem_singleton.mp hit).symm)

namespace DeepFixture
open CommonNominalFullCarrier (nominal Ty subtype_refl nominal_regular_invariant_exact)

def wrongReceiverTy : Ty := nominal 91 []
def prewriteTwin : Model :=
  {fitting with assignment := fun n =>
    if n = 53 then (wrongReceiverTy,Common.rowEmpty) else fitting.assignment n}

theorem the_other_lower_value_really_fits_before_the_exact_append532 :
    FitsFull pre prewriteTwin ∧ prewriteTwin.nativeSyntax 53 = none := by
  refine ⟨⟨?_,fun _ h => (List.not_mem_nil h).elim⟩,rfl⟩
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro e h
    change e ∈ [rootHeadRow,midHeadRow] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro _ h; cases h
  · intro _ h; cases h

theorem a_current_port_has_postwrite_meaning_but_not_that_prewrite_model532 :
    ¬ FitsFull (completedPost532 pre producer) prewriteTwin ∧
      FitsFull (completedPost532 pre producer) fitting := by
  refine ⟨?_,deep_successor_fits_without_inventing_native_syntax_of_the_receiver532.1⟩
  intro wrong
  obtain ⟨v,val,eqv⟩ := postwrite_position_gives_same_model_meaning_not_earlier_permission532
    pre port.pin prewriteTwin wrong
  change some (53,boxTy) = some (53,v) at val
  have sv : boxTy = v := congrArg Prod.snd (Option.some.inj val)
  subst v
  have law := (nominal_regular_invariant_exact 91 90 [] []).mp eqv.1
  exact (by decide : ¬ 91 = 90) law.1

noncomputable def reorderedEpoch : ReleaseRecord532 :=
  {current with epoch := {current.epoch with retained := current.epoch.retained.reverse}}

theorem same_revision_and_same_port_fail_when_only_the_three_retained_writes_are_reordered532 :
    reorderedEpoch.epoch.revision = current.epoch.revision ∧
      reorderedEpoch.port = current.port ∧
      readOriginalPort532 port 7 [reorderedEpoch] current ≠ .reopened := by
  refine ⟨rfl,rfl,?_⟩
  unfold readOriginalPort532
  apply same_public_revision_alone_does_not_authorize_a_reordered_retention532
  intro same
  have occurrences := congrArg (fun q : List Check408.Write => q.map (·.occurrence)) same
  change [[70,0,0],[70,0],[70]] = [[70],[70,0],[70,0,0]] at occurrences
  cases occurrences

end DeepFixture
end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
