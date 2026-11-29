import Yulang.GeneralDeclarativeI65I74G07C415ComputedReplayContract512
import Yulang.GeneralDeclarativeI65I74G07C415SourceFixture511

set_option maxHeartbeats 25000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
open Checker408 (Problem)
open ClosedResidual415 (ClosedWire)

def paddedOrdinary512 (padding : Nat) : Raw511 :=
  {ordinary with equations := ordinary.equations ++ [⟨padding+4,.variable (padding+4)⟩]}

def paddedAuthoredC415512 (padding : Nat) : Option Problem :=
  build [parent,child] (paddedOrdinary512 padding)

def denseC415Widths512 (w : ClosedWire) : List (Nat × Nat) :=
  [w.rootEscape,w.intEscape,w.childEscape,w.strEscape].map fun x => (x.ranks.length,x.palette.length)

def sparseC415Widths512 (w : CompactSparseC415Packet511) : List (Nat × Nat) :=
  [w.rootEscape,w.intEscape,w.childEscape,w.strEscape].map fun x => (x.entries.length,x.palette.length)

def paddedDenseC415Widths512 (padding : Nat) : Option (List (Nat × Nat)) :=
  (paddedAuthoredC415512 padding).bind fun p =>
    (computeHistoricalC415CompactPacket511 p).map denseC415Widths512

def paddedSparseC415Widths512 (padding : Nat) : Option (List (Nat × Nat)) :=
  (paddedAuthoredC415512 padding).bind fun p =>
    (computeActualNameSparseC415Packet511 p).map sparseC415Widths512

def paddedReplayDigest512 (padding : Nat) : Option (Nat × List (List Nat) × Nat × Nat) :=
  (paddedAuthoredC415512 padding).bind fun p =>
    (replayComputedSparseC415512 p).map fun v =>
      (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
        v.parent.candidate.ordinal,v.child.candidate.ordinal)

theorem a_far_disconnected_literal_alias_does_not_change_the_authored_report_observation512 :
    paddedReplayDigest512 64 = some (3,[[61,0]],0,1) ∧
      paddedReplayDigest512 4096 = some (3,[[61,0]],0,1) := by decide +kernel

theorem authored_sparse_benchmark_has_five_entries_at_every_site_for_both_sample_priorities512 :
    (paddedSparseC415Widths512 16).map (List.map Prod.fst) = some [5,5,5,5] ∧
      (paddedSparseC415Widths512 4096).map (List.map Prod.fst) = some [5,5,5,5] := by decide +kernel

theorem dense_reference_produces_the_same_four_sites_but_sizes_against_the_high_name512 :
    (paddedDenseC415Widths512 16).map (List.map Prod.fst) = some [21,21,21,21] := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
