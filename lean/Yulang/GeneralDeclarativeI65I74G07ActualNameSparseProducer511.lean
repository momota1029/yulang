import Yulang.GeneralDeclarativeI65I74G07CompactSparseProducer511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeBounds319 (Bound)
open SplitEscape446 (rawNames mask mask_mono446 mask_eq_at_each_name446 desiredSide desired_side_respects_alias446)
open List410 (colour)

def activeNames511 (s : Raw511) (site : Nat) : List Nat :=
  (rawNames s site).eraseDups

def actualNameRankOn511 (s : Raw511) (names : List Nat) (n : Nat) : Nat :=
  mask names (fun x => executablePredBit511 s x n)

def actualNameRank511 (s : Raw511) (site n : Nat) : Nat :=
  actualNameRankOn511 s (activeNames511 s site) n

theorem actual_name_grade_is_monotone_on_every_raw_bound511
    {s : Raw511} {site a b : Nat} (h : Bound s.normal a b) :
    actualNameRank511 s site a ≤ actualNameRank511 s site b := by
  apply mask_mono446
  intro x _ yes
  exact (executable_predecessor_bit_is_the_existing_directed_bound511 s x b).mpr
    (.trans ((executable_predecessor_bit_is_the_existing_directed_bound511 s x a).mp yes) h)

theorem same_grade_of_two_actual_names_is_exactly_their_bound_SCC511
    {s : Raw511} {site a b : Nat} (atA : a ∈ activeNames511 s site) (atB : b ∈ activeNames511 s site) :
    actualNameRank511 s site a = actualNameRank511 s site b ↔
      Bound s.normal a b ∧ Bound s.normal b a := by
  constructor
  · intro same
    have bits := mask_eq_at_each_name446 (activeNames511 s site)
      (fun x => executablePredBit511 s x a) (fun x => executablePredBit511 s x b) same
    have selfA := (executable_predecessor_bit_is_the_existing_directed_bound511 s a a).mpr (.refl a)
    have selfB := (executable_predecessor_bit_is_the_existing_directed_bound511 s b b).mpr (.refl b)
    exact ⟨(executable_predecessor_bit_is_the_existing_directed_bound511 s a b).mp
      ((bits a atA).symm.trans selfA), (executable_predecessor_bit_is_the_existing_directed_bound511 s b a).mp
        ((bits b atB).trans selfB)⟩
  · rintro ⟨fwd,bwd⟩
    exact Nat.le_antisymm (actual_name_grade_is_monotone_on_every_raw_bound511 fwd)
      (actual_name_grade_is_monotone_on_every_raw_bound511 bwd)

theorem actual_name_grades_have_equal_side_only_in_the_required_direction511
    {s : Raw511} {site a b : Nat} (atA : a ∈ activeNames511 s site) (atB : b ∈ activeNames511 s site)
    (same : actualNameRank511 s site a = actualNameRank511 s site b) :
    executableEscapeSide511 s site a = executableEscapeSide511 s site b := by
  obtain ⟨fwd,bwd⟩ := (same_grade_of_two_actual_names_is_exactly_their_bound_SCC511 atA atB).mp same
  rw [executable_side_is_the_original_three_colour_semantics511,
    executable_side_is_the_original_three_colour_semantics511]
  exact desired_side_respects_alias446 (.bounds fwd bwd)

theorem actual_name_rank_uses_at_most_one_bit_per_distinct_raw_name511
    (s : Raw511) (site n : Nat) :
    actualNameRank511 s site n < 2 ^ (activeNames511 s site).length :=
  SplitEscape446.mask_lt_two_power446 .. 

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
