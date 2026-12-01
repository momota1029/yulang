import Yulang.GeneralDeclarativeI65I74G07ReflexivePaddingRankScope512
import Yulang.GeneralDeclarativeI65I74G07FusedC415Fixture512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeHead320 (Models)
open GeneralNominalCommonBridge (Assignment)
open OpenTail414 (checkRawSiteCycle496)
open List410 (checkExactEscape)

def appendMoreInertAliases512 (s : Raw511) : Nat → Raw511
  | 0 => s
  | k+1 => appendWrittenSelfAlias512 (appendMoreInertAliases512 s k) (4+k)

theorem arbitrary_reflexive_support_growth_preserves_exactly_all_ordinary_models512
    (s : Raw511) (n : Nat) (m : Assignment) :
    Models (appendMoreInertAliases512 s n) m ↔ Models s m := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (appended_written_self_alias_changes_neither_ordinary_models_nor_constraints512 ..).trans ih

theorem arbitrary_reflexive_growth_preserves_both_distinct_cycle_bits512
    (s : Raw511) (n site : Nat) :
    checkRawSiteCycle496 (appendMoreInertAliases512 s n) site = checkRawSiteCycle496 s site ∧
    cachedOriginalRankCycle512 (appendMoreInertAliases512 s n) site = cachedOriginalRankCycle512 s site := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    exact ⟨(original_raw_site_bit_cannot_change_with_written_self_alias_padding512 ..).trans ih.1,
      (the_cached_historical_preflight_ignores_distant_written_self_alias_padding512 ..).trans ih.2⟩

theorem arbitrary_reflexive_support_growth_preserves_exact_historical_escape_scope512
    (s : Raw511) (n site : Nat) :
    (∃ w, checkExactEscape (appendMoreInertAliases512 s n) site w = true) ↔
      ∃ w, checkExactEscape s site w = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (written_self_alias_padding_cannot_change_historical_rank_witness_existence512 ..).trans ih

namespace LegacyFixture511
open Checker408 (Problem)

def growingActualSupportProblem512 (n : Nat) : Option Problem :=
  build [parent,child] (appendMoreInertAliases512 (paddedOrdinary512 4096) n)

def sparseOnGrowingSupport512 (n : Nat) : Option (List (Nat × Nat)) :=
  (growingActualSupportProblem512 n).bind fun p =>
    (computeActualNameSparseC415Packet511 p).map sparseC415Widths512

def materializedOnGrowingSupport512 (n : Nat) : Option (List (Nat × Nat)) :=
  (growingActualSupportProblem512 n).bind fun p =>
    (computeMaterializedOriginalC415Packet512 p).map sparseC415Widths512

def fusedOnGrowingSupport512 (n : Nat) : Option (List (Nat × Nat)) :=
  (growingActualSupportProblem512 n).bind fun p =>
    (computeFusedVerifiedOriginalC415Packet512 p).map sparseC415Widths512

theorem all_three_experimental_producers_have_the_same_widths_as_live_support_grows512 (n : Nat) :
    materializedOnGrowingSupport512 n = sparseOnGrowingSupport512 n ∧
      fusedOnGrowingSupport512 n = sparseOnGrowingSupport512 n := by
  simp [materializedOnGrowingSupport512,fusedOnGrowingSupport512,sparseOnGrowingSupport512,
    materialized_original_producer_equals_the_entire_previous_sparse_wire512,
    the_proved_fused_producer_returns_exactly_the_same_wire_and_rejection_as_the_guarded_one512]

theorem growing_the_real_support_changes_the_sparse_width_despite_a_fixed_largest_slot512 :
    (sparseOnGrowingSupport512 0).map (List.map Prod.fst) = some [5,5,5,5] ∧
    (materializedOnGrowingSupport512 4).map (List.map Prod.fst) = some [9,9,9,9] :=
  by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
