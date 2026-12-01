import Yulang.GeneralDeclarativeI65I74G07HybridStructuralEvaluator512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeGraphRows321 (observed)
open GeneralDeclarativeK2Graph321 (Path Descends path_cat)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open OpenTail414 (checkRawSiteCycle496 check_raw_site_cycle_exact496)
open OpenTail414.FiniteClosure496 (Walk run close_contained run_eq run_exact)
open List410 (checkExactEscape)

def originalMixedCycleBit512 (s : Raw511) (site : Nat) : Bool :=
  let pool := originalMixedStructuralPool512 s site
  let traced := run pool (mixedStructuralEdgeBit512 s)
  pool.any fun last => traced site last && mixedAliasBit512 s last site

theorem original_mixed_source_path_is_empty_or_has_a_real_graph_walk512
    {s : Raw511} {a b : Nat} (p : Path (originalHybridView512 s) a b) :
    a = b ∨ Walk (mixedStructuralEdgeBit512 s) a b := by
  induction p with
  | refl a => exact .inl rfl
  | next edge _ rest =>
    have first := Walk.step ((the_mixed_edge_evaluator_uses_exactly_the_original_literal_shape_and_child512 ..).mpr edge)
    rcases rest with rfl|rest
    · exact .inr first
    · exact .inr (.along first rest)

theorem a_nonempty_mixed_graph_walk_starts_with_an_actual_literal_descent512
    {s : Raw511} {a b : Nat} (p : Walk (mixedStructuralEdgeBit512 s) a b) :
    ∃ first, Descends (originalHybridView512 s) a first ∧ Path (originalHybridView512 s) first b := by
  induction p with
  | step edge =>
    exact ⟨_,(the_mixed_edge_evaluator_uses_exactly_the_original_literal_shape_and_child512 ..).mp edge,
      .refl _⟩
  | along _ _ before after =>
    obtain ⟨first,edge,tail⟩ := before
    obtain ⟨later,second,last⟩ := after
    exact ⟨first,edge,path_cat tail (.next second last)⟩

theorem the_original_mixed_cycle_bit_decides_the_exact_nonempty_original_source_walk512
    (s : Raw511) (site : Nat) :
    originalMixedCycleBit512 s site = true ↔ OriginalMixedStructuralLoop512 s site := by
  have supported := every_mixed_structural_edge_stays_in_the_finite_original_source_pool512 s site
  unfold originalMixedCycleBit512 OriginalMixedStructuralLoop512
  simp only [List.any_eq_true,Bool.and_eq_true,run_exact supported,
    mixed_alias_bit_is_exact_and_implies_model_equivalence512]
  constructor
  · rintro ⟨last,_,walk,link⟩
    obtain ⟨first,edge,rest⟩ := a_nonempty_mixed_graph_walk_starts_with_an_actual_literal_descent512 walk
    exact ⟨first,last,edge,rest,link⟩
  · rintro ⟨first,last,edge,rest,link⟩
    have leading := Walk.step
      ((the_mixed_edge_evaluator_uses_exactly_the_original_literal_shape_and_child512 ..).mpr edge)
    have walk : Walk (mixedStructuralEdgeBit512 s) site last := by
      rcases original_mixed_source_path_is_empty_or_has_a_real_graph_walk512 rest with rfl|visited
      · exact leading
      · exact .along leading visited
    have checked := (run_exact supported site last).mpr walk
    rw [run_eq supported] at checked
    exact ⟨last,(close_contained supported _ _ _ checked).2,walk,link⟩

theorem the_mixed_cycle_bit_equals_the_historical_folded_check_without_a_second_snapshot512
    (s : Raw511) (site : Nat) :
    originalMixedCycleBit512 s site = checkRawSiteCycle496 (foldFlatRowsIntoBounds511 s) site := by
  apply Bool.eq_iff_iff.mpr
  exact (the_original_mixed_cycle_bit_decides_the_exact_nonempty_original_source_walk512 s site).trans
    ((check_raw_site_cycle_exact496 ..).trans
      (historical_folded_site_cycle_is_exactly_a_nonempty_mixed_original_shape_walk512 s site)).symm

theorem no_mixed_cycle_bit_is_an_exact_preflight_for_a_historical_escape_certificate512
    (s : Raw511) (site : Nat) :
    originalMixedCycleBit512 s site = false ↔ ∃ w, checkExactEscape s site w = true := by
  rw [historical_escape_certificate_exists_exactly_without_a_nonempty_mixed_shape_walk512,
    ← the_original_mixed_cycle_bit_decides_the_exact_nonempty_original_source_walk512]
  cases originalMixedCycleBit512 s site <;> simp

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
