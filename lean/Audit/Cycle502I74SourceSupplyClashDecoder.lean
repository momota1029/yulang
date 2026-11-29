import Yulang.GeneralDeclarativeI65I74SourceSupplyClashDecoder502
import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarFixture502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502

private def exactTwoPathWire502 : StructuralClashWire502 :=
  ⟨[.visit (.field 20)],[.equation 0,.visit (.field 20)]⟩

theorem actual_two_path_decoder_checks_release_and_refuses_a_changed_row_site_and_tag502 :
    checkStructuralClashWire502 (strLedger502 true) strKey502 exactTwoPathWire502 = true ∧
    checkStructuralClashWire502 (strLedger502 false) strKey502 exactTwoPathWire502 = false ∧
    checkStructuralClashWire502 (strLedger502 true) strKey502
      {exactTwoPathWire502 with physical := [.equation 1,.visit (.field 20)]} = false ∧
    checkStructuralClashWire502 (strLedger502 true) {strKey502 with originalSite := 2}
      exactTwoPathWire502 = false ∧
    checkStructuralClashWire502 (strLedger502 true) {strKey502 with expected := .base .str}
      exactTwoPathWire502 = false := by decide +kernel

#print axioms a_structural_location_probe_reads_the_same_original_candidate_and_written_path502
#print axioms positive_structural_clash_is_exactly_the_original_finite_two_path_read502
#print axioms actual_two_path_decoder_checks_release_and_refuses_a_changed_row_site_and_tag502

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
