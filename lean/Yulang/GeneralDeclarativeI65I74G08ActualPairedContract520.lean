import Yulang.GeneralDeclarativeI65I74G08ActualPairedPostfit520
import Yulang.GeneralDeclarativeI65I74G08ExactPairedSourceReport520

set_option maxHeartbeats 58000000
set_option maxRecDepth 55000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open CandidateTape485
open ResidualScope508 (readOriginalEventTable509)

def actualPairedInnerAuthorized520 (ord : Nat) (k : CandidateVisitKey485 4) : Prop :=
  ord = 2 ∧ k = exactOpenTagKey519

theorem the_real_paired_inner_permission_is_exactly_its_original_authority520 (ord : Nat) (k : CandidateVisitKey485 4) :
    pairedInnerWirePermit520 ord k = true ↔ actualPairedInnerAuthorized520 ord k := by
  simp [pairedInnerWirePermit520,actualPairedInnerAuthorized520]

theorem the_real_same_tag_nested_report_instantiates_the_independent_complete_paired_source_judgment520 :
    Nonempty (LiteralReadyPairedReport520 pairedInnerLedger520 (pairedInnerRequests520 false)
      (readOriginalEventTable509 pairedInnerChildren520) pairedInnerChecked520 openLowerDefinedPositions519
      openLowerDefinedRel519 [0] actualPairedInnerAuthorized520 literalOuterMixedReport520) := by
  obtain ⟨⟨coords,receipt⟩,ran,yes⟩ := Option.map_eq_some_iff.mp
    (a_signed_same_outer_tag_rival_with_a_real_nested_miss_reaches_the_original_where_and_B6_write520.1)
  have packed : (pairedInnerActualReceipt520.map fun r => r.1) = some coords := by simp [ran]
  have source : (pairedInnerActualReceipt520.map fun r => r.1) = some [0] := by decide +kernel
  have same : coords = [0] := Option.some.inj (packed.symm.trans source)
  subst coords
  exact acceptance_of_the_ready_paired_full_report_recovers_its_independent_source_derivation520
    pairedInnerLedger520 (pairedInnerRequests520 false) _ pairedInnerChecked520 openLowerDefinedPositions519
    openLowerDefinedRel519 [0] pairedInnerWirePermit520 receipt actualPairedInnerAuthorized520
    the_real_paired_inner_permission_is_exactly_its_original_authority520 literalOuterMixedReport520
    literalWhereCode518 yes

def pairedBadSignedPaths520 (receipt : G05SignedReceipt489 4) : G05SignedReceipt489 4 :=
  {receipt with authoredTape := receipt.authoredTape.map fun entry =>
    if entry.1 = 2 then (entry.1,{entry.2 with paths := []}) else entry}

def checkWrongSignedNested520 :=
  pairedInnerActualReceipt520.map fun (coords,receipt) =>
    checkReadyPairedPlainReport520 pairedInnerLedger520 (pairedInnerRequests520 false)
      (readOriginalEventTable509 pairedInnerChildren520) pairedInnerChecked520 openLowerDefinedPositions519
      openLowerDefinedRel519 coords pairedInnerWirePermit520 (pairedBadSignedPaths520 receipt)
      literalOuterMixedReport520 literalWhereCode518

theorem a_valid_nested_mismatch_does_not_allow_omitting_its_independently_authorized_signed_path520 :
    checkWrongSignedNested520 = some false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
