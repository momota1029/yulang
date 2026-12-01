import Yulang.GeneralDeclarativeI65I74G07ReifyAcceptedProposal510
import Yulang.GeneralDeclarativeI65I74G07FiniteCatalogueFixture510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

theorem nodup_full_physical_requests_suffice_for_original_catalogue_address_uniqueness510 {p : FullProblem}
    (inputs : List (PhysicalPinnedSource510 p)) (distinct : (inputs.map Sigma.fst).Nodup) :
    CatalogueRequestUnique510 inputs := by
  intro q i j atI atJ
  obtain ⟨a,hI⟩ := (physical_match_membership_is_exact_for_full_request_510 ..).mp atI
  obtain ⟨b,hJ⟩ := (physical_match_membership_is_exact_for_full_request_510 ..).mp atJ
  have inI : i < (inputs.map Sigma.fst).length :=
    by simpa using (List.getElem?_eq_some_iff.mp hI).1
  have sameI : (inputs.map Sigma.fst)[i]? = some q := by simp [List.getElem?_map,hI]
  have sameJ : (inputs.map Sigma.fst)[j]? = some q := by simp [List.getElem?_map,hJ]
  exact (List.Nodup.getElem?_inj inI distinct).mp (sameI.trans sameJ.symm)

namespace Counterexample509

theorem exact_c509_fixture_has_unique_physical_source_requests510 : CatalogueRequestUnique510 exactPinnedSources510 := by
  apply nodup_full_physical_requests_suffice_for_original_catalogue_address_uniqueness510
  change [root509,child509].Nodup
  refine List.nodup_cons.mpr ⟨?_,by simp⟩
  intro conflict
  have equal := List.mem_singleton.mp conflict
  have length := congrArg (fun q : I72.Request => q.occurrence.length) equal
  contradiction

theorem automatic_generation_reconstructs_each_accepted_c509_literal_proposal_in_its_original_wire510
    (rows : List (RetainedEquation problem509.state.base))
    (accepted : proposeFlatWrites509 ledger509 (readEventsFromPinnedInputs510 exactPinnedSources510)
      site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 finalWire509 = some rows) :
    deriveProposalAtTableBound510 ledger509 exactPinnedSources510 site509.key originalEndpoint509
      originalEndpoint509 actualUse509.key preparedWire509 =
      some ⟨orderedVisit509,selectedResult509,finalWire509,rows⟩ := by
  exact old_accepted_proposal_is_rebuilt_with_identical_report_and_rows510 ledger509 exactPinnedSources510
    exact_c509_fixture_has_unique_physical_source_requests510 site509.key originalEndpoint509 originalEndpoint509
    actualUse509.key selectedResult509 finalWire509 cataloguedWire509 rows
    (selected_packets_roundtrip_using_only_the_old_three_nat_fields509 site509.key cataloguedWire509) accepted

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
