import Yulang.GeneralDeclarativeI65I74G07SparseRankRenumber511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeWitnessRank350 (rank)
open SplitEscape446 (rawNames)
open List410 (ExactEscapeWire checkExactEscape colour)

def usedRankValues511 (s : Raw511) (site : Nat) (w : ExactEscapeWire) : List Nat :=
  ((rawNames s site).map (rank w.ranks)).eraseDups

def recodeUsedRank511 (values : List Nat) (r : Nat) : Nat := countBeforeGrade511 values r

def repaletteUsedRanks511 (values old : List Nat) : List Nat :=
  List.ofFn fun j : Fin (values.length+1) =>
    ((values.find? fun x => recodeUsedRank511 values x == j.val).map (colour old)).getD 2

theorem recoding_retains_the_grade_order_on_the_values_it_actually_lists511
    (values : List Nat) {a b : Nat} (foundB : b ∈ values) :
    (a ≤ b ↔ recodeUsedRank511 values a ≤ recodeUsedRank511 values b) := by
  constructor
  · intro h
    exact attained_grade_counts_are_monotone511 h values
  · intro h
    by_cases yes : a ≤ b
    · exact yes
    · exact False.elim (Nat.not_lt_of_ge h
        (attained_grade_counts_are_strict_at_an_actual_grade511 (Nat.lt_of_not_ge yes) values foundB))

theorem repalette_looks_up_the_original_colour_of_every_used_rank511
    (values old : List Nat) {r : Nat} (seen : r ∈ values) :
    colour old r = colour (repaletteUsedRanks511 values old) (recodeUsedRank511 values r) := by
  let code := recodeUsedRank511 values
  have room : code r < values.length+1 := Nat.lt_succ_of_le (List.length_filter_le ..)
  have ex : ∃ t, (values.find? fun x => code x == code r) = some t :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨r,seen,beq_self_eq_true _⟩)
  obtain ⟨t,exactLookup⟩ := ex
  have present : t ∈ values := List.mem_of_find?_eq_some exactLookup
  have bit : (code t == code r) = true := List.find?_some (p := fun x => code x == code r) exactLookup
  have same : code t = code r := beq_iff_eq.mp bit
  have eq : t = r := Nat.le_antisymm
    ((recoding_retains_the_grade_order_on_the_values_it_actually_lists511 values seen).mpr (Nat.le_of_eq same))
    ((recoding_retains_the_grade_order_on_the_values_it_actually_lists511 values present).mpr (Nat.le_of_eq same.symm))
  subst t
  have room' : recodeUsedRank511 values r < values.length+1 := room
  have lookup' : (values.find? fun x => recodeUsedRank511 values x == recodeUsedRank511 values r) = some r :=
    exactLookup
  change colour old r = (repaletteUsedRanks511 values old)[recodeUsedRank511 values r]?.getD 2
  simp only [repaletteUsedRanks511,List.getElem?_ofFn,dite_eq_left room',lookup',
    Option.map_some,Option.getD_some]

def compactSparseHistory511 (s : Raw511) (site : Nat) (w : ExactEscapeWire) : SparseOldEscape511 :=
  let values := usedRankValues511 s site w
  ⟨(rawNames s site).eraseDups.map (fun k => (k,recodeUsedRank511 values (rank w.ranks k))),
    repaletteUsedRanks511 values w.palette⟩

private theorem lookup_map_at_present_key511 (names : List Nat) (f : Nat → Nat)
    {k : Nat} (member : k ∈ names) :
    (names.map fun n => (n,f n)).lookup k = some (f k) := by
  induction names with
  | nil => cases member
  | cons head tail ih =>
    by_cases equal : k = head
    · subst head
      simp
    · have bit : (k == head) = false := beq_eq_false_iff_ne.mpr equal
      simp [List.lookup,bit,ih ((List.mem_cons.mp member).resolve_left equal)]

private theorem dense_rank_of_a_used_name_is_in_used_values511 (s : Raw511) (site : Nat)
    (w : ExactEscapeWire) {n : Nat} (used : n ∈ rawNames s site) :
    rank w.ranks n ∈ usedRankValues511 s site w :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem used)

theorem compact_sparse_escape_keeps_the_entire_old_boolean_and_caps_both_tables511
    (s : Raw511) (site : Nat) (w : ExactEscapeWire) :
    checkSparseOldEscape511 s site (compactSparseHistory511 s site w) = checkExactEscape s site w ∧
      (compactSparseHistory511 s site w).entries.length = (rawNames s site).eraseDups.length ∧
      (compactSparseHistory511 s site w).palette.length = (usedRankValues511 s site w).length + 1 := by
  let values := usedRankValues511 s site w
  let out := compactSparseHistory511 s site w
  refine ⟨?_,by simp [compactSparseHistory511],by simp [compactSparseHistory511,repaletteUsedRanks511]⟩
  change checkEscapeByRankLookup511 s site out.lookup out.palette =
    checkEscapeByRankLookup511 s site (rank w.ranks) w.palette
  symm
  have exactGrade (n : Nat) (used : n ∈ rawNames s site) :
      out.lookup n = recodeUsedRank511 values (rank w.ranks n) := by
    have retained := List.mem_eraseDups.mpr used
    simp [out,SparseOldEscape511.lookup,compactSparseHistory511,values,lookup_map_at_present_key511 _ _ retained]
  apply local_grade_order_and_colours_determine_the_historical_boolean511
  · intro a b atA atB
    rw [exactGrade a atA,exactGrade b atB]
    exact recoding_retains_the_grade_order_on_the_values_it_actually_lists511 values
      (dense_rank_of_a_used_name_is_in_used_values511 s site w atB)
  · intro n used
    rw [exactGrade n used]
    exact repalette_looks_up_the_original_colour_of_every_used_rank511 values w.palette
      (dense_rank_of_a_used_name_is_in_used_values511 s site w used)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
