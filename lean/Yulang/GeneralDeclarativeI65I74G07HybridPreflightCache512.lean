import Yulang.GeneralDeclarativeI65I74G07HybridCycleEvaluator512
import Yulang.GeneralDeclarativeI65I74G07RecursiveRecordModelCharacterization512
import Yulang.GeneralDeclarativeI65I74G07PaddedC415OrdinaryModel512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeGraphRows321 (shapeOf)
open OpenTail414 (checkRawSiteCycle496)
open OpenTail414.FiniteClosure496 (Graph run)
open List410 (checkExactEscape)

def cachedDirectedOn512 (table : Graph) (a b : Nat) : Bool :=
  (a == b) || table a b

def cachedAliasOn512 (table : Graph) (a b : Nat) : Bool :=
  cachedDirectedOn512 table a b && cachedDirectedOn512 table b a

def cachedMixedStructuralOn512 (s : Raw511) (table : Graph) (source child : Nat) : Bool :=
  s.equations.any fun row =>
    cachedAliasOn512 table source row.left &&
      ((shapeOf row.right).map fun head => head.children.contains child).getD false

def cachedOriginalRankCycle512 (s : Raw511) (site : Nat) : Bool :=
  let directed := mixedDirectedGraph512 s
  let pool := originalMixedStructuralPool512 s site
  let traced := run pool (cachedMixedStructuralOn512 s directed)
  pool.any fun last => traced site last && cachedAliasOn512 directed last site

theorem cached_original_source_rank_bit_is_the_same_as_the_uncached_exact_checker512
    (s : Raw511) (site : Nat) :
    cachedOriginalRankCycle512 s site = originalMixedCycleBit512 s site := rfl

theorem cached_original_source_rank_bit_matches_the_folded_rank_bit_on_every_input512
    (s : Raw511) (site : Nat) :
    cachedOriginalRankCycle512 s site = checkRawSiteCycle496 (foldFlatRowsIntoBounds511 s) site :=
  (cached_original_source_rank_bit_is_the_same_as_the_uncached_exact_checker512 s site).trans
    (the_mixed_cycle_bit_equals_the_historical_folded_check_without_a_second_snapshot512 s site)

def deriveWithCachedOriginalRankPreflight512 (s : Raw511) (site : Nat) : Option SparseOldEscape511 :=
  if cachedOriginalRankCycle512 s site then none
  else some (actualNameSparseCandidate511 (foldFlatRowsIntoBounds511 s) site)

theorem changing_only_the_preflight_to_the_cached_original_graph_keeps_the_exact_old_packet512
    (s : Raw511) (site : Nat) :
    deriveWithCachedOriginalRankPreflight512 s site = deriveActualNameOldEscape511 s site := by
  simp only [deriveWithCachedOriginalRankPreflight512,deriveActualNameOldEscape511,
    cached_original_source_rank_bit_matches_the_folded_rank_bit_on_every_input512]

theorem the_actual_recursive_record_passes_the_raw_bit_but_fails_the_cached_historical_preflight512 :
    checkRawSiteCycle496 actualRegularRecordGap512 0 = false ∧
      cachedOriginalRankCycle512 actualRegularRecordGap512 0 = true ∧
      deriveWithCachedOriginalRankPreflight512 actualRegularRecordGap512 0 = none := by decide +kernel

theorem the_concrete_high_padded_benchmark_still_passes_the_cached_historical_preflight512 :
    ((deriveWithCachedOriginalRankPreflight512 (LegacyFixture511.paddedOrdinary512 4096) 0)
      |>.map fun w => w.entries.length) = some 5 := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
