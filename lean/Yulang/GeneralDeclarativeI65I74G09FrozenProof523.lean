import Yulang.GeneralDeclarativeI65I74G09ExactDiagnostic522

namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522

/-- The original source supply stays in the frozen statement. Once its
typed candidate tape is supplied, the existing finite checker witnesses
the exact scoped decision; this does not produce the tape or scheduler. -/
theorem fixed_G09_goal_holds_for_the_original_supplied_stable_scope523 : G09Goal := by
  intro _ p s t
  exact ⟨checkStableG09Ambiguity522 t,
    stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 t⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
