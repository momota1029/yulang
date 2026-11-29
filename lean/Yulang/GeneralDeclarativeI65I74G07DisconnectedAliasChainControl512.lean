import Yulang.GeneralDeclarativeI65I74G07DualMaterializedC415512

set_option maxHeartbeats 25000000
set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

open Checker408 (Problem)
open GeneralDeclarativeHead320 (Equation Models)
open CommonNominalFullCarrier (Equivalent subtype_refl)
open OpenTail414 (checkRawSiteCycle496)

def writtenAliasChainRows512 (count : Nat) : List Equation :=
  (List.range count).map fun i => ⟨100+i,.variable (101+i)⟩

def chainsOverPaddedOrdinary512 (count : Nat) : Raw511 :=
  let original := paddedOrdinary512 4096
  {original with equations := original.equations ++ writtenAliasChainRows512 count}

theorem every_real_disconnected_alias_chain_row_is_kept_in_the_auxiliary_graph512 (count : Nat) :
    (writtenAliasChainRows512 count).all (fun row => !isWrittenReflexiveAlias512 row) = true := by
  apply List.all_eq_true.mpr
  intro row used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  have different : 100+i ≠ 101+i := by omega
  simp [isWrittenReflexiveAlias512,beq_eq_false_iff_ne.mpr different]

theorem the_authored_control_with_real_alias_edges_has_an_ordinary_model_for_every_length512
    (count : Nat) :
    Models (chainsOverPaddedOrdinary512 count) originalPaddedC415Assignment512 := by
  have base := every_padded_authored_benchmark_has_a_real_original_ordinary_assignment512 4096
  refine ⟨base.1,?_⟩
  intro row used
  rcases List.mem_append.mp used with before|new
  · exact base.2 row before
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp new
    change Equivalent (originalPaddedC415Assignment512 (100+i)).1
      (originalPaddedC415Assignment512 (101+i)).1
    rw [Nat.add_comm 100 i,Nat.add_comm 101 i]
    exact ⟨subtype_refl _,subtype_refl _⟩

def realAliasChainProblem512 (n : Nat) : Option Problem :=
  build [parent,child] (chainsOverPaddedOrdinary512 n)

def rankOnlyOnRealAliasChain512 (n : Nat) : Option (List (Nat × Nat)) :=
  (realAliasChainProblem512 n).bind fun p =>
    (computeMaterializedOriginalC415Packet512 p).map sparseC415Widths512

def dualOnRealAliasChain512 (n : Nat) : Option (List (Nat × Nat)) :=
  (realAliasChainProblem512 n).bind fun p =>
    (computeDualMaterializedC415Packet512 p).map sparseC415Widths512

theorem the_control_alias_chain_does_not_create_a_raw_or_historical_cycle_at_the_original_root512 :
    checkRawSiteCycle496 (chainsOverPaddedOrdinary512 4) 0 = false ∧
      cachedOriginalRankCycle512 (chainsOverPaddedOrdinary512 4) 0 = false := by
  let raw := chainsOverPaddedOrdinary512 4
  change checkRawSiteCycle496 raw 0 = false ∧ cachedOriginalRankCycle512 raw 0 = false
  rw [← original_raw_site_check_is_exact_even_through_explicit_pair_data512 raw 0,
    cached_original_source_rank_bit_matches_the_folded_rank_bit_on_every_input512 raw 0,
    ← one_shared_original_table_supplies_the_exact_folded_preflight_at_any_site512 raw 0 0,
    ← reading_materialized_original_tables_is_exactly_reading_the_shared_graph512 raw 0]
  decide +kernel

theorem the_real_alias_chain_control_returns_the_old_exact_historical_replay512 :
    ((realAliasChainProblem512 8).bind fun p =>
      ((computeDualMaterializedC415Packet512 p).bind (replaySparseC415Direct511 p)).map fun v =>
      (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
        v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
