import Yulang.GeneralDeclarativeI65I74G07ChosenInput517
import Yulang.GeneralDeclarativeI65I74G07NativeRivalFixture510

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.NativeRivalFixture510

def tryReadOriginalOnlyWinner517 (origins : List GeneralDeclarativeI65.Origin)
    (routes : List GeneralDeclarativeI65.Alias) :=
  let p := rivalProblem510 (actualRivalState510 origins routes)
  let known := rivalFixtureVisibleChecked510 origins routes
  (readOriginalBindingRow510 q510 1 2 winner510 pointBindings510).bind fun read =>
    (checkCandidateAtPinnedCapture510 p known read).map fun candidate =>
      (⟨winner510,candidate.val,1,known winner510 candidate.val.inScope⟩ : ChosenHeadInput517 p q510)

def rebuildOriginalWinnerAndRivals517 (origins : List GeneralDeclarativeI65.Origin)
    (routes : List GeneralDeclarativeI65.Alias) :=
  (tryReadOriginalOnlyWinner517 origins routes).bind assembleChosenHead517

theorem chosen_ordinary_head_without_supplied_tape_reconstructs_the_actual_native_miss_and_two_ordinals517 :
    (rebuildOriginalWinnerAndRivals517 [realOrigin510] []).map
      (fun h => (h.origin.visibleOrdinal,h.origin.rawOrdinal,h.decl.id,h.tape.waits)) =
        some (1,2,92,false) := by decide +kernel

theorem a_readable_winner_with_a_missing_or_ambiguous_origin_is_not_a_settled_selection517 :
    (tryReadOriginalOnlyWinner517 [] []).isSome = true ∧
    (rebuildOriginalWinnerAndRivals517 [] []).isSome = false ∧
    (tryReadOriginalOnlyWinner517 [realOrigin510,otherOrigin510] [⟨5,6,[601]⟩]).isSome = true ∧
    (rebuildOriginalWinnerAndRivals517 [realOrigin510,otherOrigin510] [⟨5,6,[601]⟩]).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.NativeRivalFixture510
