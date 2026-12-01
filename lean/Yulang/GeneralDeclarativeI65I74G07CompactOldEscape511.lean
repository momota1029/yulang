import Yulang.GeneralDeclarativeI65I74G07DenseEscapePalette511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open SplitEscape446 (SplitReady splitCheck446 split_check_reflects_actual_rows446 rawLimit
  root_inside446 write_name_inside446 writeNames flatEnd shapeChildren
  desiredSide desired_side_respects_alias446 desired_side_moves_forward446)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed shapeOf literal_head)
open GeneralDeclarativeWitnessRank350 (rank)
open List410 (ExactEscapeWire aliasRow aliasRanks checkExactEscape)
open OpenTail414 (checkRawSiteCycle496)

theorem dense_escape_wire_satisfies_each_old_raw_split_obligation511
    (s : Raw511) (site : Nat) (safe : ¬ AliasCycle s (observed s) site) :
    SplitReady s site (denseEscapeWire511 s site) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ _ h => dense_bound_rank_preserves_all_directed_raw_bounds511 s site h
  · intro row atRow name eq
    have src : row.left < rawLimit s site := write_name_inside446 atRow List.mem_cons_self
    have target : name < rawLimit s site :=
      write_name_inside446 atRow (List.mem_cons_of_mem _
        (List.mem_append_left _ (by simp [flatEnd,eq])))
    rw [an_active_dense_grade_picks_exactly_the_original_escape_colour511 s site _ src,
      an_active_dense_grade_picks_exactly_the_original_escape_colour511 s site _ target]
    have asAlias : GeneralDeclarativeLowerKnown321.Alias s row.left name := by
      cases row
      dsimp at eq ⊢
      subst_vars
      exact .forward atRow
    exact desired_side_respects_alias446 asAlias
  · rw [an_active_dense_grade_picks_exactly_the_original_escape_colour511 s site _ (root_inside446 s site)]
    simp [desiredSide,alias_refl]
  · intro row atRow head decoded entered n actual
    have src : row.left < rawLimit s site := write_name_inside446 atRow List.mem_cons_self
    have target : n < rawLimit s site :=
      write_name_inside446 atRow (List.mem_cons_of_mem _
        (List.mem_append_right _ (by simpa [shapeChildren,decoded] using actual)))
    rw [an_active_dense_grade_picks_exactly_the_original_escape_colour511 s site _ target]
    rw [an_active_dense_grade_picks_exactly_the_original_escape_colour511 s site _ src] at entered
    exact desired_side_moves_forward446 safe entered ⟨head,literal_head atRow decoded,actual⟩

private theorem old_rank_check_from_dense_split_on_folded511 (s : Raw511) (site : Nat)
    (w : ExactEscapeWire) (ready : SplitReady (foldFlatRowsIntoBounds511 s) site w) :
    checkExactEscape (foldFlatRowsIntoBounds511 s) site w = true := by
  have expanded := (split_check_reflects_actual_rows446).mpr ready
  unfold splitCheck446 at expanded
  obtain ⟨tail,shapes⟩ := Bool.and_eq_true_iff.mp expanded
  obtain ⟨prefixBits,root⟩ := Bool.and_eq_true_iff.mp tail
  obtain ⟨bounds,_⟩ := Bool.and_eq_true_iff.mp prefixBits
  have aliases :
      s.equations.all (aliasRow (rank w.ranks)) = true := by
    apply List.all_eq_true.mpr
    intro e here
    unfold aliasRow
    split
    next n flat =>
      have fw : (e.left,n) ∈ (foldFlatRowsIntoBounds511 s).normal.intervals :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,here,by simp [flatBounds511,flat]⟩)
      have bw : (n,e.left) ∈ (foldFlatRowsIntoBounds511 s).normal.intervals :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,here,by simp [flatBounds511,flat]⟩)
      exact decide_eq_true (Nat.le_antisymm (ready.boundShape _ _ (.interval fw))
        (ready.boundShape _ _ (.interval bw)))
    next => rfl
  unfold checkExactEscape aliasRanks
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bounds,aliases⟩,root⟩,shapes⟩

def deriveCompactOldEscape511 (s : Raw511) (site : Nat) : Option ExactEscapeWire :=
  let folded := foldFlatRowsIntoBounds511 s
  if checkRawSiteCycle496 folded site then none else some (denseEscapeWire511 folded site)

theorem returned_compact_wire_passes_the_unchanged_old_C410_checker511
    (s : Raw511) (site : Nat) (w : ExactEscapeWire) (made : deriveCompactOldEscape511 s site = some w) :
    checkExactEscape s site w = true := by
  let folded := foldFlatRowsIntoBounds511 s
  have unchanged := old_C410_rank_check_is_unchanged_by_the_folded_interval_presentation511 s site w
  cases flag : checkRawSiteCycle496 folded site with
  | true => simp [deriveCompactOldEscape511,folded,flag] at made
  | false =>
    have eq : denseEscapeWire511 folded site = w :=
      Option.some.inj (by simpa [deriveCompactOldEscape511,folded,flag] using made)
    have safe := (existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mp flag
    rw [← unchanged,← eq]
    exact old_rank_check_from_dense_split_on_folded511 s site _
      (dense_escape_wire_satisfies_each_old_raw_split_obligation511 folded site safe)

theorem compact_executable_certificate_exists_exactly_in_the_historical_wire_scope511
    (s : Raw511) (site : Nat) :
    (deriveCompactOldEscape511 s site).isSome = true ↔ ∃ w, checkExactEscape s site w = true := by
  constructor
  · intro hits
    obtain ⟨w,produced⟩ := Option.isSome_iff_exists.mp hits
    exact ⟨w,returned_compact_wire_passes_the_unchanged_old_C410_checker511 s site w produced⟩
  · intro existsOld
    have safe := (an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511 ..).mp existsOld
    have bit := (existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mpr safe
    simp [deriveCompactOldEscape511,bit]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
