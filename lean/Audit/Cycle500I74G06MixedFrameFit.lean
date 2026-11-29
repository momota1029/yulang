import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 16000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
open OpenTail414.SpecX4 (tripletAliasModel495 original_three_named_masks_have_a_fitting_model495
  spanOrigins494 spanRows494 tripletAliasRows495 tripletReportTable496)
open CommonNominalFullCarrier (subtype_refl common_union_is_join)
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeWitnessOrigins350 (Attached visible)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeDemand320 (WhereMeaning)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

private def signedRow500 : Common.Row := fun effect => effect = (56,[1,-2])

private def model500 : I72.Model :=
  let prior := tripletAliasModel495 99
  {prior with
    assignment := fun n => if 100 ≤ n then (.base .int,signedRow500) else prior.assignment n
    nativeSyntax := fun n =>
      if n = 100 then some lowerNative500 else if n = 110 then some upperNative500 else prior.nativeSyntax n}

theorem original_mixed_authored_frame_has_a_real_fitting_model500 :
    Fits (example500 .none).old.state model500 := by
  have old := original_three_named_masks_have_a_fitting_model495 99
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro atom present
    change atom ∈ nativeAtoms500 at present
    simp only [nativeAtoms500,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact Common.rowLe_refl _
      | exact subtype_refl _
      | exact ((common_union_is_join _ _ _).mp (subtype_refl _)).1
      | exact (common_union_is_join _ _ _).mpr ⟨subtype_refl _,subtype_refl _⟩
  · intro pair present
    change pair ∈ [(0,3),(3,6),(2,5),(5,8),(1,4),(4,7)] at present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl
    · exact old.1.1.1.2 (0,3) (by decide +kernel)
    · exact old.1.1.1.2 (3,6) (by decide +kernel)
    · exact old.1.1.1.2 (2,5) (by decide +kernel)
    · exact old.1.1.1.2 (5,8) (by decide +kernel)
    · exact subtype_refl _
    · exact subtype_refl _
  · intro row present
    change row ∈ (tripletAliasRows495 99).equations at present
    simp only [tripletAliasRows495,spanRows494,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row impossible
    change row ∈ [] at impossible
    cases impossible
  · intro o present
    change o ∈ spanOrigins494 ++ [nativeLoOrigin500,nativeHiOrigin500] at present
    simp only [spanOrigins494,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl <;> rfl

private def authorizedOne500 : G06FrameAuthority498 (example500 .none) :=
  (· = site500 .none)

private theorem distinct_frame_authority500 :
    G06FrameInputExact498 (receipt500 .none) authorizedOne500 := by
  intro a
  constructor
  · intro yes
    change a = site500 .none at yes
    cases yes
    exact ⟨[8,1,1],rfl⟩
  · rintro ⟨token,found⟩
    by_cases h : token = [8,1,1]
    · exact (Option.some.inj (by simpa [receipt500,h] using found)).symm
    · simp [receipt500,h] at found

private def backed500 (flag : Bool) :
    Supported (example500 .none).old.state.core.current.ordinary (isSuppliedCompletion498 flag) :=
  let old := twoRoleIndependentSupport498 flag
  ⟨old.derivesFrom,fun {_ _} proof => old.ordinary proof⟩

private theorem original_support_exact500 (flag : Bool) :
    G06SupportExact498 (backed500 flag) (twoRoleEvidenceTable498 flag) := by
  have old := the_physical_table_agrees_with_the_independently_given_owner_completion498 flag
  obtain ⟨⟨attached⟩,completed,rows⟩ := old
  refine ⟨⟨⟨attached.authored,attached.produced⟩⟩,completed,?_⟩
  intro row
  rw [backed_iff]
  exact (rows row).trans (backed_iff (twoRoleIndependentSupport498 flag) row)

private theorem no_added_typed_conflict500 (flag : Bool) :
    G06ConflictInputExact498 (backed500 flag) (fun _ _ => false) (fun _ => False) :=
  ⟨fun _ => by simp,fun _ no => False.elim no⟩

theorem concrete_mixed_ready_reports_the_same_actual_where_in_one_fitting_model500 :
    Fits (example500 .none).old.state model500 ∧
    G06OriginalModelEvidence498 model500 authorizedOne500 (.ready (site500 .none).key) := by
  have yes : checkG06ConcreteEnvelope499 (example500 .none) (twoRoleEvidenceTable498 true)
      (receipt500 .none) (fun _ _ => false) (.inr (.ready (site500 .none).key)) (.inr packet500) = true :=
    by decide +kernel
  have fit := original_mixed_authored_frame_has_a_real_fitting_model500
  exact ⟨fit,(concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    (original_support_exact500 true) distinct_frame_authority500 (no_added_typed_conflict500 true)
    _ packet500 yes).2 _ fit⟩

#print axioms original_mixed_authored_frame_has_a_real_fitting_model500
#print axioms concrete_mixed_ready_reports_the_same_actual_where_in_one_fitting_model500

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
