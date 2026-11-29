import Yulang.GeneralDeclarativeI65I74G08ActualMixedOpenRoster519
import Yulang.GeneralDeclarativeI65I74G08AttachedHeadMeaning518
import Yulang.GeneralDeclarativeI65I74PlainMergedEvents416

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open CommonNominalFullCarrier (Ty variant Equivalent Subtype subtype_refl)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def mixedOpenActualModel519 : I72.Model :=
  {mergeFixtureModel517 with assignment := fun n =>
    (if n = 10 ∨ n = 11 ∨ n = 12 then variant fixtureTag517 .exactEmpty else .exactEmpty,Common.rowEmpty)}

theorem the_signed_open_mixed_source_has_an_actual_joint_fitting_model519 :
    Fits mixedOpenProblem519.old.state mixedOpenActualModel519 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row member
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at member
    cases member
  · intro row member
    change row ∈ [(10,11),(11,12)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> exact subtype_refl _
  · intro row member
    change row ∈ mixedOpenRows519 at member
    simp only [mixedOpenRows519,wholeFixtureRows517,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact eqv_refl _
    · exact eqv_refl _
    · exact eqv_refl _
    · exact
        PlainMerged416.self_join_is_semantically_idempotent416 (.exactEmpty : Ty)
    · exact eqv_refl _
    · exact eqv_refl _
  · intro row member
    change row ∈ [] at member
    cases member
  · intro row member
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
