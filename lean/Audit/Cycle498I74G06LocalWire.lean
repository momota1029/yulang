import Yulang.GeneralDeclarativeI65I74G06LocalWire498
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open OpenTail414.SpecX4 (rawCycleLocalProblem496 tripletAliasFull495 tripletReportTable496)
open GeneralDeclarativeWitnessOrigins350 (Table)

private def wrongBodyKey498 : G06SiteKey498 :=
  ⟨1,1,0,8,0,66,0,[61,89,0],7,(2,5,8),[(2,5,8)],[]⟩
private def arbitraryKnownMark498 : G06ConflictKey498 :=
  ⟨1,1,0,(0,3,6),4,⟨4,.primitive (.scalar .str) []⟩,.base .int,.base .str⟩

theorem real_raw_root_is_not_hidden_by_unrelated_inputs_or_a_fake_positive498 :
    checkG06LocalWire498 rawCycleLocalProblem496 ⟨[],[],[]⟩ (fun _ => none) (fun _ _ => true)
      (fun _ _ => false) .rawRoot ⟨[],[]⟩ = true ∧
    checkG06LocalWire498 rawCycleLocalProblem496 ⟨[],[],[]⟩ (fun _ => none) (fun _ _ => true)
      (fun _ _ => false) (.positiveMismatch arbitraryKnownMark498) ⟨[],[]⟩ = false ∧
    checkG06LocalWire498 rawCycleLocalProblem496 ⟨[],[],[]⟩ (fun _ => none) (fun _ _ => true)
      (fun _ _ => false) (.delayed wrongBodyKey498) ⟨[],[]⟩ = false ∧
    checkG06LocalWire498 (tripletAliasFull495 99) (tripletReportTable496 []) (fun _ => none) (fun _ _ => true)
      (fun _ _ => true) (.delayed wrongBodyKey498) ⟨[],[]⟩ = false := by decide +kernel

#print axioms g06_named_availability_exact_given_a_correlated_body_reader498
#print axioms g06_partial_direct_wire_exact_with_independent_correlated_reader498
#print axioms actual_raw_k2_overrides_local_wires_before_any_external_reader498
#print axioms real_raw_root_is_not_hidden_by_unrelated_inputs_or_a_fake_positive498
#print axioms a_malformed_g06_local_table_does_not_certify_a_local_outcome498
end Yulang.GeneralDeclarativeI65.I72.G06Scope498
