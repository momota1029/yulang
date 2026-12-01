import Yulang.GeneralDeclarativeI65I74SplitEscapeFinite446
import Yulang.GeneralDeclarativeI65I74G07C415ReadOriginalBodies511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeHead320 (Equation)
abbrev Raw511 := GeneralDeclarativeHead320.State
open GeneralDeclarativeWitnessRank350 (rank atom)
open List410 (ExactEscapeWire aliasRanks aliasRow checkExactEscape exactShapeEscape)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)
open SplitEscape446 (SplitReady finiteWire finite_wire_ready446)

def flatBounds511 (e : Equation) : List (Nat × Nat) :=
  match e.right with
  | .variable n => [(e.left,n),(n,e.left)]
  | _ => []

def foldFlatRowsIntoBounds511 (s : Raw511) : Raw511 :=
  {s with normal := {s.normal with intervals := s.normal.intervals ++ s.equations.flatMap flatBounds511}}

private theorem little_bound_pair_exact511 (r : Nat → Nat) (e : Equation) :
    (flatBounds511 e).all (fun pair => decide (r pair.1 ≤ r pair.2)) = aliasRow r e := by
  rcases e with ⟨u,right⟩
  cases right <;> try rfl
  next n =>
    simp only [flatBounds511,aliasRow,List.all_cons,List.all_nil,Bool.and_true]
    exact Bool.eq_iff_iff.mpr (by simp [Bool.and_eq_true,Nat.le_antisymm_iff])

private theorem bound_pairs_just_restate_the_literal_alias_checks511 (r : Nat → Nat)
    (rs : List Equation) :
    (rs.flatMap flatBounds511).all (fun pair => decide (r pair.1 ≤ r pair.2)) =
      rs.all (aliasRow r) := by
  induction rs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.all_append,List.all_cons,little_bound_pair_exact511,ih]

theorem old_C410_rank_check_is_unchanged_by_the_folded_interval_presentation511
    (s : Raw511) (site : Nat) (w : ExactEscapeWire) :
    checkExactEscape (foldFlatRowsIntoBounds511 s) site w = checkExactEscape s site w := by
  simp only [checkExactEscape,aliasRanks,foldFlatRowsIntoBounds511,List.all_append,
    bound_pairs_just_restate_the_literal_alias_checks511]
  cases s.equations.all (aliasRow (rank w.ranks)) <;> simp

private theorem old_C410_witness_on_folded_raw_of_split_ready511 (s : Raw511) (site : Nat)
    (w : ExactEscapeWire) (h : SplitReady (foldFlatRowsIntoBounds511 s) site w) :
    checkExactEscape (foldFlatRowsIntoBounds511 s) site w = true := by
  simp only [checkExactEscape,aliasRanks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,h.rootZero⟩,?_⟩
  · intro fact found
    cases fact with
    | rowLe => rfl
    | tyLe lo hi =>
      cases lo <;> cases hi <;>
        first | rfl | exact decide_eq_true (h.boundShape _ _ (.constraint found))
  · intro pair found
    exact h.boundShape _ _ (.interval found)
  · intro e inEqs
    unfold aliasRow
    split
    next n asFlat =>
      have first : (e.left,n) ∈ (foldFlatRowsIntoBounds511 s).normal.intervals :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,inEqs,by simp [flatBounds511,asFlat]⟩)
      have second : (n,e.left) ∈ (foldFlatRowsIntoBounds511 s).normal.intervals :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,inEqs,by simp [flatBounds511,asFlat]⟩)
      exact decide_eq_true (Nat.le_antisymm (h.boundShape _ _ (.interval first))
        (h.boundShape _ _ (.interval second)))
    next => rfl
  · intro e inEqs
    unfold exactShapeEscape
    split
    · rfl
    next shape decoded =>
      by_cases near : w.side e.left ≤ 1
      · simp only [near,ite_true,List.all_eq_true,decide_eq_true_eq]
        exact fun n child => h.edges _ inEqs shape decoded near n child
      · simp [near]

theorem an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511
    (s : Raw511) (site : Nat) :
    (∃ w, checkExactEscape s site w = true) ↔
      ¬ AliasCycle (foldFlatRowsIntoBounds511 s) (observed (foldFlatRowsIntoBounds511 s)) site := by
  constructor
  · rintro ⟨w,yes⟩
    exact List410.exact_escape_refutes_raw_root_K2410 (s:=foldFlatRowsIntoBounds511 s) (w:=w)
      ((old_C410_rank_check_is_unchanged_by_the_folded_interval_presentation511 s site w).trans yes)
  · intro safe
    let raw := foldFlatRowsIntoBounds511 s
    let w := finiteWire raw site
    exact ⟨w,(old_C410_rank_check_is_unchanged_by_the_folded_interval_presentation511 s site w).symm.trans
      (old_C410_witness_on_folded_raw_of_split_ready511 s site w (finite_wire_ready446 raw site safe))⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
