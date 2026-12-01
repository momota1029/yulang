import Yulang.GeneralDeclarativeI65I74G07ExecutableEscapeSides511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeWitnessRank350 (rank)
open GeneralDeclarativeLowerKnown321 (Alias)
open SplitEscape446 (rawLimit desiredSide desired_side_respects_alias446)
open List410 (ExactEscapeWire colour)

def denseEscapePalette511 (s : Raw511) (site limit : Nat) (ranks : List Nat) : List Nat :=
  List.ofFn fun g : Fin (limit+2) =>
    match ranks.findIdx? (fun detected => detected == g.val) with
    | none => 2
    | some n => executableEscapeSide511 s site n

def denseEscapeWire511 (s : Raw511) (site : Nat) : ExactEscapeWire :=
  let limit := rawLimit s site
  let ranks := denseBoundRanks511 s limit
  ⟨ranks,denseEscapePalette511 s site limit ranks⟩

theorem dense_escape_certificate_size_is_linear_in_the_raw_name_range511 (s : Raw511) (site : Nat) :
    (denseEscapeWire511 s site).ranks.length = rawLimit s site ∧
      (denseEscapeWire511 s site).palette.length = rawLimit s site + 2 := by
  simp [denseEscapeWire511,denseBoundRanks511,executableBoundGrades511,denseEscapePalette511]

private theorem dense_rank_table_length511 (s : Raw511) (limit : Nat) :
    (denseBoundRanks511 s limit).length = limit := by
  simp [denseBoundRanks511,executableBoundGrades511]

private theorem actual_dense_code_has_space_in_the_palette511 (s : Raw511) (limit n : Nat)
    (inside : n < limit) : rank (denseBoundRanks511 s limit) n < limit + 2 := by
  rw [dense_rank_of_an_actual_name_uses_its_own_verified_grade511 s limit n inside]
  have count : countBeforeGrade511 (executableBoundGrades511 s limit)
      (rank (SplitEscape446.boundGrades s.normal limit) n) ≤ limit := by
    unfold countBeforeGrade511
    exact Nat.le_trans (List.length_filter_le ..) (by simp [executableBoundGrades511])
  omega

theorem an_active_dense_grade_picks_exactly_the_original_escape_colour511
    (s : Raw511) (site n : Nat) (inside : n < rawLimit s site) :
    (denseEscapeWire511 s site).side n = desiredSide s site n := by
  let limit := rawLimit s site
  let rs := denseBoundRanks511 s limit
  let grade := rank rs n
  have rsLen : rs.length = limit := dense_rank_table_length511 s limit
  have nIn : n < rs.length := rsLen.symm ▸ inside
  have room : grade < limit+2 := actual_dense_code_has_space_in_the_palette511 s limit n inside
  have atName : rs[n]? = some grade := by simp [grade,rank,List.getElem?_eq_getElem nIn]
  have member : grade ∈ rs := List.mem_of_getElem? atName
  obtain ⟨j,located⟩ : ∃ j, rs.findIdx? (fun detected => detected == grade) = some j :=
    ⟨_,List.findIdx?_eq_some_of_exists ⟨grade,member,by simp⟩⟩
  obtain ⟨jIn,eq,_⟩ := List.findIdx?_eq_some_iff_getElem.mp located
  have equal : rank rs j = grade := by
    have exactAt : rs[j]'jIn = grade := beq_iff_eq.mp eq
    simp [rank,List.getElem?_eq_getElem jIn,exactAt]
  have same : GeneralDeclarativeBounds319.Bound s.normal j n ∧ GeneralDeclarativeBounds319.Bound s.normal n j :=
    equal_dense_grades_at_active_names_are_genuine_bound_SCCs511 s limit j n (rsLen ▸ jIn) inside equal
  change colour (denseEscapePalette511 s site limit rs) grade = _
  unfold colour denseEscapePalette511
  simp only [List.getElem?_ofFn,dite_eq_left room,located,Option.getD_some]
  exact (executable_side_is_the_original_three_colour_semantics511 s site j).trans
    (desired_side_respects_alias446 (.bounds same.1 same.2))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
