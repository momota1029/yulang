import Yulang.GeneralDeclarativeI65I74G07ActualNameSparseProducer511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (rawNames)
open List410 (colour)

def actualRankValues511 (s : Raw511) (site : Nat) : List Nat :=
  ((activeNames511 s site).map (actualNameRank511 s site)).eraseDups

def activeNameCode511 (s : Raw511) (site k : Nat) : Nat :=
  recodeUsedRank511 (actualRankValues511 s site) (actualNameRank511 s site k)

def actualNamePalette511 (s : Raw511) (site : Nat) : List Nat :=
  List.ofFn fun j : Fin ((actualRankValues511 s site).length+1) =>
    (((activeNames511 s site).find? fun n => activeNameCode511 s site n == j.val).map
      (executableEscapeSide511 s site)).getD 2

def actualNameSparseCandidate511 (s : Raw511) (site : Nat) : SparseOldEscape511 :=
  ⟨(activeNames511 s site).map (fun n => (n,activeNameCode511 s site n)),actualNamePalette511 s site⟩

private theorem rank_of_an_actual_name_is_attained511 (s : Raw511) (site x : Nat)
    (used : x ∈ activeNames511 s site) :
    actualNameRank511 s site x ∈ actualRankValues511 s site :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem used)

theorem active_name_code_preserves_all_raw_bounds511 {s : Raw511} {site a b : Nat}
    (used : b ∈ activeNames511 s site) (bnd : GeneralDeclarativeBounds319.Bound s.normal a b) :
    activeNameCode511 s site a ≤ activeNameCode511 s site b :=
  (recoding_retains_the_grade_order_on_the_values_it_actually_lists511 (actualRankValues511 s site)
    (rank_of_an_actual_name_is_attained511 s site b used)).mp (actual_name_grade_is_monotone_on_every_raw_bound511 bnd)

theorem active_sparse_code_returns_the_original_side511 (s : Raw511) (site x : Nat)
    (real : x ∈ activeNames511 s site) :
    colour (actualNamePalette511 s site) (activeNameCode511 s site x) = executableEscapeSide511 s site x := by
  let code := activeNameCode511 s site
  let names := activeNames511 s site
  have room : code x < (actualRankValues511 s site).length+1 :=
    Nat.lt_succ_of_le (List.length_filter_le ..)
  obtain ⟨y,exactLookup⟩ : ∃ y, (names.find? fun n => code n == code x) = some y :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x,real,beq_self_eq_true _⟩)
  have atY : y ∈ names := List.mem_of_find?_eq_some exactLookup
  have observed : (code y == code x) = true := List.find?_some (p := fun k => code k == code x) exactLookup
  have same : code y = code x := beq_iff_eq.mp observed
  have rankEq : actualNameRank511 s site y = actualNameRank511 s site x := Nat.le_antisymm
    ((recoding_retains_the_grade_order_on_the_values_it_actually_lists511 (actualRankValues511 s site)
      (rank_of_an_actual_name_is_attained511 s site x real)).mpr (Nat.le_of_eq same))
    ((recoding_retains_the_grade_order_on_the_values_it_actually_lists511 (actualRankValues511 s site)
      (rank_of_an_actual_name_is_attained511 s site y atY)).mpr (Nat.le_of_eq same.symm))
  change (actualNamePalette511 s site)[code x]?.getD 2 = _
  change code x < (actualRankValues511 s site).length+1 at room
  unfold actualNamePalette511
  rw [List.getElem?_ofFn,dite_eq_left room]
  change ((names.find? fun n => code n == code x).map (executableEscapeSide511 s site)).getD 2 = _
  rw [exactLookup,Option.map_some,Option.getD_some]
  exact actual_name_grades_have_equal_side_only_in_the_required_direction511 atY real rankEq

theorem runtime_candidate_rank_and_palette_lengths_depend_on_actual_support511 (s : Raw511) (site : Nat) :
    (actualNameSparseCandidate511 s site).entries.length = (activeNames511 s site).length ∧
      (actualNameSparseCandidate511 s site).palette.length = (actualRankValues511 s site).length+1 := by
  simp [actualNameSparseCandidate511,actualNamePalette511]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
