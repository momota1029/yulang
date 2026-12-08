import Yulang.I147ExteriorResultsC704
import Yulang.I147ScalarCoverageC704
import Yulang.I147LexicalCoverageC704

/-! Availability is proved separately from the once-fixed exterior.
The input-only scope, the entry and the three propositions are unchanged. -/
namespace Yulang.I147.C704.Fixed

open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C703

theorem every_selected_source_gets_an_actual_checked_scheme
    (p : Program s n) (inside : selectable p = true) :
    (checkedChoice p).isSome = true := by
  cases p with
  | family i => exact any_selected_symbolic_source_has_a_real_published_choice i inside
  | ground i =>
    change (ResumePilot.admittedScope (.ground (n := n) i) ||
      scalarPublicScope i || lexicalScope i) = true at inside
    by_cases prior : ResumePilot.admittedScope (.ground (n := n) i) = true
    · simp only [checkedChoice,prior,dite_true]
      exact option_map_keeps_an_actual_result _ (priorRead_total _ prior)
    · by_cases scalar : scalarPublicScope i = true
      · simp only [checkedChoice,prior,scalar,ite_true]
        exact option_map_keeps_an_actual_result _ (ScalarProof.the_scalar_gate_guarantees_a_real_public_checked_choice i scalar)
      · have lexical : lexicalScope i = true := by
          have old : ResumePilot.admittedScope (.ground (n := n) i) = false := Bool.eq_false_iff.mpr prior
          have raw : scalarPublicScope i = false := Bool.eq_false_iff.mpr scalar
          simpa only [old,raw,Bool.false_or] using inside
        simp only [checkedChoice,prior,scalar]
        exact checked_lexical_gate_guarantees_actual_publication i lexical

theorem all_sources_in_the_frozen_fragment_are_covered : Coverage := by
  intro s n p _ inside _
  exact every_selected_source_gets_an_actual_checked_scheme p
    ((Bool.and_eq_true_iff.mp (show accepts p = true from inside)).2)

theorem frozen_completeness_and_exactness : CompleteExact :=
  complete_exact_reduces_to_real_public_coverage all_sources_in_the_frozen_fragment_are_covered

theorem frozen_principal_scheme : Principal :=
  principal_reduces_to_real_public_coverage all_sources_in_the_frozen_fragment_are_covered

theorem frozen_refutation_soundness : RejectionSound :=
  any_emitted_refutation_is_sound

end Yulang.I147.C704.Fixed
