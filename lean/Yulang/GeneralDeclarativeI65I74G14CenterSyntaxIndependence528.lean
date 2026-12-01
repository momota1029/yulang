import Yulang.GeneralDeclarativeI65I74G14FixtureModels528
import Yulang.GeneralDeclarativeI65I74G14LegacyBoundary528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture

def alternateCenterSyntax528 : Model :=
  {realModel528 false with nativeSyntax := fun j =>
    if j = a528.center then some highOrigin528.endpoint else (realModel528 false).nativeSyntax j}

theorem an_unattested_center_literal_does_not_replace_either_authored_endpoint528 :
    alternateCenterSyntax528.nativeSyntax a528.center = some highOrigin528.endpoint ∧
    FitsFull problem528.state alternateCenterSyntax528 ∧
    ∀ w, readActualProjection528 w alternateCenterSyntax528 = readActualProjection528 w (realModel528 false) := by
  have prior := (both_models_fit_the_same_actual_nonpoint_record_endpoints_without_any_center_literal528 false).1
  refine ⟨rfl,(fits_iff_fitsFull_liftState actualState528 _).mp ?_,?_⟩
  · refine ⟨prior.1.1,?_⟩
    intro o seen
    change o ∈ [lowOrigin528,highOrigin528] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl|rfl <;> rfl
  · intro w
    exact an_observation_reads_only_the_actual_center_type_but_not_native_syntax_or_endpoints528 w _ _ rfl

theorem the_same_three_original_target_equalities_survive_an_unused_center_literal_change528 :
    FitsWithProjections528 problem528 exactFixtureTape528 alternateCenterSyntax528 := by
  have base := an_unattested_center_literal_does_not_replace_either_authored_endpoint528
  have actual := exact_optional_fixed_target_can_fail_after_projection_writes_with_both_other_targets_still_fitting528.1
  refine ⟨base.2.1,?_⟩
  intro w seen
  obtain ⟨v,atRead,atTarget⟩ := actual.2 w seen
  rw [←base.2.2 w] at atRead
  exact ⟨v,atRead,atTarget⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528.Fixture
