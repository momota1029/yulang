import Yulang.GeneralDeclarativeI65I74G07ActualNameCandidate511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeWitnessRank350 (atom rank)
open GeneralDeclarativeGraphRows321 (shapeOf observed literal_head)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open SplitEscape446 (rawNames writeNames flatEnd shapeChildren desiredSide desired_side_moves_forward446)
open List410 (aliasRanks aliasRow exactShapeEscape checkExactEscape)

private theorem maps_key_lookup511 (names : List Nat) (f : Nat → Nat) {n : Nat}
    (used : n ∈ names) : (names.map (fun k => (k,f k))).lookup n = some (f n) := by
  induction names with
  | nil => cases used
  | cons p ps ih =>
    by_cases same : n = p
    · subst p
      simp
    · have test : (n == p) = false := beq_eq_false_iff_ne.mpr same
      simp [List.lookup,test,ih ((List.mem_cons.mp used).resolve_left same)]

theorem sparse_actual_name_lookup_gets_its_verified_code511
    (s : Raw511) (site n : Nat) (used : n ∈ rawNames s site) :
    (actualNameSparseCandidate511 s site).lookup n = activeNameCode511 s site n := by
  have hit : n ∈ activeNames511 s site := List.mem_eraseDups.mpr used
  simp [SparseOldEscape511.lookup,actualNameSparseCandidate511,maps_key_lookup511 _ _ hit]

private theorem every_original_support_name_is_in_the_folded_support511
    {s : Raw511} {site n : Nat} (used : n ∈ rawNames s site) :
    n ∈ rawNames (foldFlatRowsIntoBounds511 s) site := by
  simp only [rawNames,List.mem_cons,List.mem_append] at used ⊢
  rcases used with here|ordinary|interval|row
  · exact Or.inl here
  · exact Or.inr (Or.inl ordinary)
  · obtain ⟨ab,atPair,atName⟩ := List.mem_flatMap.mp interval
    exact Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨ab,List.mem_append_left _ atPair,atName⟩)))
  · exact Or.inr (Or.inr (Or.inr row))

theorem actual_names_candidate_passes_the_unmodified_sparse_check_in_the_historical_scope511
    (s : Raw511) (site : Nat)
    (safe : ¬AliasCycle (foldFlatRowsIntoBounds511 s) (observed (foldFlatRowsIntoBounds511 s)) site) :
    checkSparseOldEscape511 s site (actualNameSparseCandidate511 (foldFlatRowsIntoBounds511 s) site) = true := by
  let folded := foldFlatRowsIntoBounds511 s
  let w := actualNameSparseCandidate511 folded site
  let grade := w.lookup
  have code (k : Nat) (inRaw : k ∈ rawNames s site) :
      grade k = activeNameCode511 folded site k :=
    sparse_actual_name_lookup_gets_its_verified_code511 folded site k
      (every_original_support_name_is_in_the_folded_support511 inRaw)
  have side (k : Nat) (inRaw : k ∈ rawNames s site) :
      List410.colour w.palette (grade k) = desiredSide folded site k := by
    rw [code k inRaw]
    exact (active_sparse_code_returns_the_original_side511 folded site k
      (List.mem_eraseDups.mpr (every_original_support_name_is_in_the_folded_support511 inRaw))).trans
      (executable_side_is_the_original_three_colour_semantics511 folded site k)
  have bounds {a b : Nat} (atA : a ∈ rawNames s site) (atB : b ∈ rawNames s site)
      (ordered : GeneralDeclarativeBounds319.Bound folded.normal a b) : grade a ≤ grade b := by
    rw [code a atA,code b atB]
    exact active_name_code_preserves_all_raw_bounds511
      (List.mem_eraseDups.mpr (every_original_support_name_is_in_the_folded_support511 atB)) ordered
  change checkEscapeByRankLookup511 s site grade w.palette = true
  simp only [checkEscapeByRankLookup511,aliasRanks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro e used
    cases e with
    | rowLe => rfl
    | tyLe lo hi =>
      cases lo <;> cases hi <;> try rfl
      next a b =>
        exact decide_eq_true (bounds
          (bound_atom_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
          (bound_atom_name_is_in_actual_raw_rank_support511 used (List.mem_cons_of_mem _ List.mem_cons_self))
          (.constraint used))
  · intro e used
    exact bounds (bound_interval_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
      (bound_interval_name_is_in_actual_raw_rank_support511 used (List.mem_cons_of_mem _ List.mem_cons_self))
      (.interval (List.mem_append_left _ used))
  · intro e used
    unfold aliasRow
    split
    next target isFlat =>
      have src := equation_name_is_in_actual_raw_rank_support511 (site:=site) used List.mem_cons_self
      have dest := equation_name_is_in_actual_raw_rank_support511 (site:=site) (n:=target) used
        (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [flatEnd,isFlat])))
      have fwd : (e.left,target) ∈ folded.normal.intervals :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,used,by simp [flatBounds511,isFlat]⟩)
      have bwd : (target,e.left) ∈ folded.normal.intervals :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,used,by simp [flatBounds511,isFlat]⟩)
      exact decide_eq_true (Nat.le_antisymm (bounds src dest (.interval fwd)) (bounds dest src (.interval bwd)))
    next => rfl
  · rw [side site List.mem_cons_self]
    simp [desiredSide,alias_refl]
  · intro e used
    unfold exactShapeEscape
    split
    · rfl
    next shape decoded =>
      have src := equation_name_is_in_actual_raw_rank_support511 (site:=site) used List.mem_cons_self
      simp only [Function.comp_apply,side e.left src]
      split
      · rename_i near
        apply List.all_eq_true.mpr
        intro child found
        have dest := equation_name_is_in_actual_raw_rank_support511 (site:=site) (n:=child) used
          (List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa [shapeChildren,decoded] using found)))
        exact decide_eq_true ((side child dest).trans (desired_side_moves_forward446 safe near ⟨shape,literal_head used decoded,found⟩))
      · rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
