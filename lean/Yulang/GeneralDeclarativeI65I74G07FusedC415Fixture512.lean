import Yulang.GeneralDeclarativeI65I74G07FusedVerifiedOriginalC415512

set_option maxHeartbeats 20000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def paddedFusedC415Widths512 (padding : Nat) : Option (List (Nat × Nat)) :=
  (paddedAuthoredC415512 padding).bind fun p =>
    (computeFusedVerifiedOriginalC415Packet512 p).map sparseC415Widths512

theorem the_fused_producer_returns_exactly_the_same_widths_for_every_authored_padding512
    (padding : Nat) :
    paddedFusedC415Widths512 padding = paddedSparseC415Widths512 padding := by
  simp only [paddedFusedC415Widths512,paddedSparseC415Widths512,
    the_proved_fused_producer_returns_exactly_the_same_wire_and_rejection_as_the_guarded_one512,
    materialized_original_producer_equals_the_entire_previous_sparse_wire512]

theorem actual_written_source_with_a_far_inert_name_passes_fused_production_and_independent_replay512 :
    ((paddedAuthoredC415512 65536).map fun p =>
      ((computeFusedVerifiedOriginalC415Packet512 p).bind (replaySparseC415Direct511 p)).isSome) = some true :=
  by decide +kernel

def withOriginalRootCycle512 :=
  build [parent,child] {ordinary with equations := ordinary.equations ++ [⟨0,.variant 73 (.variable 0)⟩]}

theorem proved_fusion_does_not_admit_the_actual_original_raw_structural_self_cycle512 :
    (withOriginalRootCycle512.bind computeFusedVerifiedOriginalC415Packet512).isSome = false :=
  by decide +kernel

theorem independent_sparse_replay_still_rejects_an_altered_candidate_after_fusion512 :
    ((paddedAuthoredC415512 4096).map fun p =>
      ((computeFusedVerifiedOriginalC415Packet512 p).bind fun w =>
        replaySparseC415Direct511 p {w with childOrdinal := w.parentOrdinal}).isSome) = some false :=
  by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
