import Yulang.GeneralDeclarativeI65I74G07ExactOriginalRankProduction512

set_option maxHeartbeats 20000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def paddedSharedC415Widths512 (padding : Nat) : Option (List (Nat × Nat)) :=
  (paddedAuthoredC415512 padding).bind fun p =>
    (computeSharedOriginalC415Packet512 p).map sparseC415Widths512

theorem shared_original_table_has_the_same_widths_as_the_old_sparse_table_for_every_padding512
    (padding : Nat) :
    paddedSharedC415Widths512 padding = paddedSparseC415Widths512 padding := by
  simp only [paddedSharedC415Widths512,paddedSparseC415Widths512,
    the_single_shared_original_graph_produces_the_exact_same_entire_C415_wire512]

theorem huge_disconnected_name_keeps_the_same_four_small_packets_on_the_original_shared_path512 :
    paddedSharedC415Widths512 65536 = some [(5,6),(5,6),(5,6),(5,6)] := by decide +kernel

theorem the_shared_C415_source_is_typed_and_replays_the_exact_same_original_where_observation512 :
    ((paddedAuthoredC415512 4096).bind fun p =>
      ((computeSharedOriginalC415Packet512 p).bind (replaySparseC415Direct511 p)).map fun v =>
        (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
          v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) :=
  by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
