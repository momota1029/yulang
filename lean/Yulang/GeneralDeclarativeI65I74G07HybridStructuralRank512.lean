import Yulang.GeneralDeclarativeI65I74G07HybridSourceAlias512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeGraphRows321 (observed structural)
open GeneralDeclarativeK2Graph321 (View Descends Path)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open List410 (checkExactEscape)

def originalHybridView512 (s : Raw511) : View :=
  fun startSite shape => ∃ writer, HybridSourceAlias512 s startSite writer ∧ observed s writer shape

def OriginalMixedStructuralLoop512 (s : Raw511) (site : Nat) : Prop :=
  ∃ first last, Descends (originalHybridView512 s) site first ∧
    Path (originalHybridView512 s) first last ∧ HybridSourceAlias512 s last site

theorem every_folded_structural_step_reads_the_original_literal_shape_with_mixed_reach512
    (s : Raw511) :
    structural (foldFlatRowsIntoBounds511 s) = originalHybridView512 s := by
  funext startSite shape
  apply propext
  constructor
  · rintro ⟨src,link,actual⟩
    exact ⟨src,(folded_alias_means_mutual_mixed_reach_and_no_new_semantic_assumption512 ..).mp link,actual⟩
  · rintro ⟨src,link,actual⟩
    exact ⟨src,(folded_alias_means_mutual_mixed_reach_and_no_new_semantic_assumption512 ..).mpr link,actual⟩

theorem historical_folded_site_cycle_is_exactly_a_nonempty_mixed_original_shape_walk512
    (s : Raw511) (site : Nat) :
    AliasCycle (foldFlatRowsIntoBounds511 s) (observed (foldFlatRowsIntoBounds511 s)) site ↔
      OriginalMixedStructuralLoop512 s site := by
  change (∃ first last, Descends (structural (foldFlatRowsIntoBounds511 s)) site first ∧
    Path (structural (foldFlatRowsIntoBounds511 s)) first last ∧ GeneralDeclarativeLowerKnown321.Alias (foldFlatRowsIntoBounds511 s) last site) ↔ _
  unfold OriginalMixedStructuralLoop512
  rw [every_folded_structural_step_reads_the_original_literal_shape_with_mixed_reach512]
  simp only [folded_alias_means_mutual_mixed_reach_and_no_new_semantic_assumption512]

theorem historical_escape_certificate_exists_exactly_without_a_nonempty_mixed_shape_walk512
    (s : Raw511) (site : Nat) :
    (∃ w, checkExactEscape s site w = true) ↔ ¬OriginalMixedStructuralLoop512 s site :=
  (an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511 s site).trans
    (not_congr (historical_folded_site_cycle_is_exactly_a_nonempty_mixed_original_shape_walk512 s site))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
