import Yulang.GeneralDeclarativeI65I74G07ReflexiveSourcePadding512
import Yulang.GeneralDeclarativeI65I74G07HybridPreflightCache512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeGraphRows321 (observed structural shapeOf)
open GeneralDeclarativeK2Graph321 (Descends Path)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open OpenTail414 (checkRawSiteCycle496 check_raw_site_cycle_exact496)
open List410 (checkExactEscape)

theorem written_self_alias_padding_adds_no_literal_shape512 (s : Raw511) (n : Nat) :
    observed (appendWrittenSelfAlias512 s n) = observed s := by
  funext a head
  apply propext
  constructor
  · rintro ⟨e,used,decoded⟩
    rcases List.mem_append.mp used with old|only
    · exact ⟨e,old,decoded⟩
    · have same := List.mem_singleton.mp only
      cases same
      cases decoded
  · rintro ⟨e,used,decoded⟩
    exact ⟨e,List.mem_append_left _ used,decoded⟩

theorem written_self_alias_padding_preserves_the_entire_original_structural_view512 (s : Raw511) (n : Nat) :
    structural (appendWrittenSelfAlias512 s n) = structural s := by
  funext a head
  apply propext
  constructor
  · rintro ⟨writer,alias,shape⟩
    have same := (original_raw_aliases_ignore_appended_written_self_aliases512 s n a writer).mp alias
    rw [written_self_alias_padding_adds_no_literal_shape512] at shape
    exact ⟨writer,same,shape⟩
  · rintro ⟨writer,alias,shape⟩
    have same := (original_raw_aliases_ignore_appended_written_self_aliases512 s n a writer).mpr alias
    rw [← written_self_alias_padding_adds_no_literal_shape512 s n] at shape
    exact ⟨writer,same,shape⟩

theorem original_raw_site_bit_cannot_change_with_written_self_alias_padding512
    (s : Raw511) (site added : Nat) :
    checkRawSiteCycle496 (appendWrittenSelfAlias512 s added) site = checkRawSiteCycle496 s site := by
  apply Bool.eq_iff_iff.mpr
  rw [check_raw_site_cycle_exact496,check_raw_site_cycle_exact496]
  change (∃ first last, Descends (structural (appendWrittenSelfAlias512 s added)) site first ∧
    Path (structural (appendWrittenSelfAlias512 s added)) first last ∧
    GeneralDeclarativeLowerKnown321.Alias (appendWrittenSelfAlias512 s added) last site) ↔
    (∃ first last, Descends (structural s) site first ∧ Path (structural s) first last ∧
      GeneralDeclarativeLowerKnown321.Alias s last site)
  simp only [written_self_alias_padding_preserves_the_entire_original_structural_view512,
    original_raw_aliases_ignore_appended_written_self_aliases512]

theorem mixed_aliases_and_mixed_structural_view_are_unchanged_by_written_self_padding512
    (s : Raw511) (added : Nat) :
    (∀ a b, HybridSourceAlias512 (appendWrittenSelfAlias512 s added) a b ↔ HybridSourceAlias512 s a b) ∧
      originalHybridView512 (appendWrittenSelfAlias512 s added) = originalHybridView512 s := by
  have alias (a b : Nat) : HybridSourceAlias512 (appendWrittenSelfAlias512 s added) a b ↔
      HybridSourceAlias512 s a b := by
    simp [HybridSourceAlias512,folded_mixed_bound_proofs_ignore_appended_written_self_aliases512]
  refine ⟨alias,?_⟩
  funext a head
  apply propext
  simp [originalHybridView512,alias,written_self_alias_padding_adds_no_literal_shape512]

theorem written_self_alias_padding_cannot_change_historical_rank_witness_existence512
    (s : Raw511) (site added : Nat) :
    (∃ w, checkExactEscape (appendWrittenSelfAlias512 s added) site w = true) ↔
      ∃ w, checkExactEscape s site w = true := by
  have retained := mixed_aliases_and_mixed_structural_view_are_unchanged_by_written_self_padding512 s added
  simp only [historical_escape_certificate_exists_exactly_without_a_nonempty_mixed_shape_walk512,
    OriginalMixedStructuralLoop512,retained.1,retained.2]

theorem the_cached_historical_preflight_ignores_distant_written_self_alias_padding512
    (s : Raw511) (site added : Nat) :
    cachedOriginalRankCycle512 (appendWrittenSelfAlias512 s added) site =
      cachedOriginalRankCycle512 s site := by
  apply Bool.eq_iff_iff.mpr
  have retained := mixed_aliases_and_mixed_structural_view_are_unchanged_by_written_self_padding512 s added
  simp only [cached_original_source_rank_bit_is_the_same_as_the_uncached_exact_checker512,
    the_original_mixed_cycle_bit_decides_the_exact_nonempty_original_source_walk512,
    OriginalMixedStructuralLoop512,retained.1,retained.2]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
