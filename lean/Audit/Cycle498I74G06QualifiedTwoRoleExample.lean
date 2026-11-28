import Yulang.GeneralDeclarativeI65I74G06VariableFieldRecord498
import Yulang.GeneralDeclarativeI65I74G06LocalWire498
import Yulang.GeneralDeclarativeI65I74G06TwoRoleCompletion498

set_option maxHeartbeats 13000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open OpenTail414.SpecX4 (spanRoots494)

private def oneSourceAuthority498 : G06FrameAuthority498 sourceProblem498 :=
  (· = exactSite498)

private def oneSourceDecoder498 : G06ReadFrame498 sourceProblem498 :=
  fun tokens => if tokens = [8,1,1] then some exactSite498 else none

private theorem one_source_decoder_is_independent_of_readiness498 :
    G06FrameInputExact498 oneSourceDecoder498 oneSourceAuthority498 := by
  intro a
  constructor
  · intro same
    cases same
    exact ⟨[8,1,1],rfl⟩
  · rintro ⟨tok,fromSource⟩
    by_cases h : tok = [8,1,1]
    · have eq : exactSite498 = a := by simpa [oneSourceDecoder498,h] using fromSource
      exact eq.symm
    · simp [oneSourceDecoder498,h] at fromSource

private def onlySourceCorrelation498 : G06ReadCorrelation498 sourceProblem498 :=
  fun a _ => checkG06VariableRecordBody498 a ⟨spanRoots494,20,14⟩

private theorem real_source_correlation_checker_is_exact_at_the_supplied_frame498 :
    G06CorrelationInputExact498 oneSourceAuthority498 onlySourceCorrelation498 := by
  constructor
  · intro a _ _ checked
    exact g06_variable_body_builds_its_own_correlated_reads498 a _ checked
  · intro a authority _
    change a = exactSite498 at authority
    subst a
    exact ⟨[],by decide +kernel⟩

private theorem width_example_has_no_asserted_positive_mismatch498 (flag : Bool) :
    G06ConflictInputExact498 (twoRoleIndependentSupport498 flag) (fun _ _ => false) (fun _ => False) := by
  constructor
  · intro key
    simp
  · intro _ impossible
    cases impossible

theorem the_exact_g06_example_separates_independent_pending_from_released_ready498 :
    G06LocalMeaning498 (twoRoleIndependentSupport498 false) oneSourceAuthority498 (fun _ => False)
      (.delayed exactSite498.key) ∧
    G06LocalMeaning498 (twoRoleIndependentSupport498 true) oneSourceAuthority498 (fun _ => False)
      (.ready exactSite498.key) ∧
    ¬ G06LocalMeaning498 (twoRoleIndependentSupport498 true) oneSourceAuthority498 (fun _ => False)
      (.delayed exactSite498.key) := by
  have eq (flag : Bool) (r : G06Report498) :=
    g06_partial_direct_wire_exact_with_independent_correlated_reader498
      (the_physical_table_agrees_with_the_independently_given_owner_completion498 flag)
      one_source_decoder_is_independent_of_readiness498
      (width_example_has_no_asserted_positive_mismatch498 flag)
      real_source_correlation_checker_is_exact_at_the_supplied_frame498 r
  have wait := (eq false (.delayed exactSite498.key)).mp ⟨⟨[8,1,1],[]⟩,by decide +kernel⟩
  have ready := (eq true (.ready exactSite498.key)).mp ⟨⟨[8,1,1],[]⟩,by decide +kernel⟩
  exact ⟨wait,ready,fun wrong => the_same_g06_marker_cannot_cover_both_unknown_and_known_lower498
    exactSite498.key wrong ready⟩

#print axioms one_source_decoder_is_independent_of_readiness498
#print axioms real_source_correlation_checker_is_exact_at_the_supplied_frame498
#print axioms the_exact_g06_example_separates_independent_pending_from_released_ready498
end Yulang.GeneralDeclarativeI65.I72.G06Scope498
