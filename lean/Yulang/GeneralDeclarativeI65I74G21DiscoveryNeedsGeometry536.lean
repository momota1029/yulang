import Yulang.GeneralDeclarativeI65I74G21AutomaticTapeReplay536

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeInspect321 (PatternK2)
open GeneralDeclarativePriority321 (RootRecurs)

def replaceOrdinary536 (s : State) (raw : GeneralDeclarativeHead320.State) : State :=
  { s with current := {s.current with ordinary := raw} }

namespace Actual
def rawVariant536 (tail : Equation) : State := replaceOrdinary536 rawProjectionState (rawWith tail)

theorem same_emitted_native_candidate_can_have_opposite_raw_footprint_signs536 :
    discoverEveryInput536 (rawVariant536 ignoredLoop) q 0 =
      discoverEveryInput536 (rawVariant536 rigidLoop) q 0 ∧
    (discoverEveryInput536 (rawVariant536 rigidLoop) q 0).isSome = true ∧
    (¬ PatternK2 (rawWith ignoredLoop) 1 projected) ∧
    PatternK2 (rawWith rigidLoop) 1 projected := by
  exact ⟨rfl,rfl,an_uninspected_original_variable_loop_does_not_become_pattern_K2535.2,
    the_actual_rigid_child_can_have_K2_without_a_recursive_root535.2⟩

/-- Even in this one authored one-argument family, an answer depending
only on the computed positive input tape cannot test its raw footprint.
The language equality-quotient question remains separate. -/
theorem no_assertion_from_native_receipts_alone_can_compute_that_raw_pattern_sign536 :
    ¬ ∃ detect : Option (List DiscoveredProjection536) → Bool,
      ∀ tail : Equation, detect (discoverEveryInput536 (rawVariant536 tail) q 0) = true ↔
        PatternK2 (rawWith tail) 1 projected := by
  rintro ⟨detect,represents⟩
  obtain ⟨same,_,safe,cycle⟩ := same_emitted_native_candidate_can_have_opposite_raw_footprint_signs536
  have flagged := (represents rigidLoop).mpr cycle
  rw [←same] at flagged
  exact safe ((represents ignoredLoop).mp flagged)

end Actual
end Yulang.G21OriginalKind535
