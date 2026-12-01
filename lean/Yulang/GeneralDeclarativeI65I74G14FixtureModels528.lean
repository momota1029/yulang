import Yulang.GeneralDeclarativeI65I74G14FixtureSource528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture

open CommonNominalFullCarrier (Ty Subtype Equivalent record mask subtype_refl common_record_mono common_union_is_join)
open GeneralDictionaryInspectionHeads215 (tagged_scalar tag_subtype)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def tailType528 : Ty := record 6 (.base .str) .exactEmpty
def widerField528 : Ty := .union (.base .bool) (.base .int)
def centerType528 : Ty := record 5 (.base .bool) tailType528
def highType528 : Ty := record 5 widerField528 tailType528
def chosenType528 (wrongOptional : Bool) (n : Nat) : Ty :=
  if n = 10 ∨ n = 11 then centerType528
  else if n = 12 then highType528
  else if n = 21 then widerField528
  else if n = 30 ∨ n = 31 then tailType528
  else if n = 52 then mask [5] centerType528
  else if n = 51 ∧ wrongOptional = true then .base .int
  else .base .bool
def realModel528 (wrongOptional : Bool) : Model :=
  {WholeMerge517.Fixture.mergeFixtureModel517 with
   assignment := fun n => (chosenType528 wrongOptional n,Common.rowEmpty)
   nativeSyntax := fun n => if n=10 then some lowOrigin528.endpoint else if n=12 then some highOrigin528.endpoint else none}

private theorem center_to_wider_endpoint528 : Subtype centerType528 highType528 :=
  common_record_mono 5
    ((common_union_is_join (.base .bool) (.base .int) widerField528).mp (subtype_refl _)).1
    (subtype_refl _)

theorem both_models_fit_the_same_actual_nonpoint_record_endpoints_without_any_center_literal528
    (wrongOptional : Bool) :
    FitsFull problem528.state (realModel528 wrongOptional) ∧
    (realModel528 wrongOptional).nativeSyntax a528.center = none := by
  refine ⟨(fits_iff_fitsFull_liftState actualState528 _).mp ?_,rfl⟩
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro i h
    change i ∈ ([] : List (PresenceNormalForm.Atom Nat)) at h
    cases h
  · intro pair h
    change pair ∈ [(10,11),(11,12)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact subtype_refl _
    · exact center_to_wider_endpoint528
  · intro eq h
    change eq ∈ ordinary528.equations at h
    simp only [ordinary528,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact eqv_refl _
  · intro i h
    cases h
  · intro origin h
    change origin ∈ [lowOrigin528,highOrigin528] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl

theorem original_model_reads_required_optional_and_masked_residual_at_same_center528
    (b : Bool) :
    readActualProjection528 expectedReq528 (realModel528 b) = some (.base .bool) ∧
    readActualProjection528 expectedOpt528 (realModel528 b) = some (.base .bool) ∧
    readActualProjection528 expectedResidual528 (realModel528 b) = some (mask [5] centerType528) := by
  exact ⟨rfl,rfl,rfl⟩

theorem exact_optional_fixed_target_can_fail_after_projection_writes_with_both_other_targets_still_fitting528 :
    FitsWithProjections528 problem528 exactFixtureTape528 (realModel528 false) ∧
    FitsWithProjections528 problem528 [expectedReq528,expectedResidual528] (realModel528 true) ∧
    ¬ FitsWithProjections528 problem528 exactFixtureTape528 (realModel528 true) := by
  refine ⟨⟨(both_models_fit_the_same_actual_nonpoint_record_endpoints_without_any_center_literal528 false).1,?_⟩,
    ⟨(both_models_fit_the_same_actual_nonpoint_record_endpoints_without_any_center_literal528 true).1,?_⟩,?_⟩
  · intro w found
    change w ∈ [expectedReq528,expectedOpt528,expectedResidual528] at found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl
    · exact ⟨.base .bool,rfl,eqv_refl _⟩
    · exact ⟨.base .bool,rfl,eqv_refl _⟩
    · exact ⟨mask [5] centerType528,rfl,eqv_refl _⟩
  · intro w found
    change w ∈ [expectedReq528,expectedResidual528] at found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl
    · exact ⟨.base .bool,rfl,eqv_refl _⟩
    · exact ⟨mask [5] centerType528,rfl,eqv_refl _⟩
  · intro fit
    obtain ⟨v,read,wrong⟩ := fit.2 expectedOpt528 (by simp [exactFixtureTape528])
    have same : v = (.base .bool : Ty) := Option.some.inj (read.symm.trans rfl)
    subst v
    have bad : Equivalent (.base .int) (.base .bool) := wrong
    cases tag_subtype (tagged_scalar .int) (tagged_scalar .bool) bad.1

theorem exact_mask_hides_only_the_original_field_and_preserves_the_live_sibling528 :
    let proj := GeneralDeclarativeRecordChannel330.project
    proj 5 false [] (mask [5] centerType528) = none ∧
    proj 6 false [] (mask [5] centerType528) = some (.base .str) ∧
    proj 6 true [] (mask [5] centerType528) = proj 6 true [] centerType528 ∧
    proj 5 false [] (mask [6] centerType528) = some (.base .bool) ∧
    proj 6 false [] (mask [6] centerType528) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture
