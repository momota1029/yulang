import Yulang.GeneralDeclarativeI65I74G07RawRankSupport511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (rawNames rawLimit mem_below_cap446)
open GeneralDeclarativeWitnessRank350 (rank)
open List410 (ExactEscapeWire checkExactEscape colour)

structure SparseOldEscape511 where
  entries : List (Nat × Nat)
  palette : List Nat

def SparseOldEscape511.lookup (w : SparseOldEscape511) (n : Nat) : Nat :=
  (w.entries.lookup n).getD 0

def checkSparseOldEscape511 (s : Raw511) (site : Nat) (w : SparseOldEscape511) : Bool :=
  checkEscapeByRankLookup511 s site w.lookup w.palette

def sparseOfHistory511 (s : Raw511) (site : Nat) (w : ExactEscapeWire) : SparseOldEscape511 :=
  ⟨(rawNames s site).eraseDups.map (fun n => (n, rank w.ranks n)), w.palette⟩

def historyOfSparse511 (s : Raw511) (site : Nat) (w : SparseOldEscape511) : ExactEscapeWire :=
  ⟨List.ofFn (fun i : Fin (rawLimit s site) => w.lookup i), w.palette⟩

private theorem lookup_mapped_grade511 (names : List Nat) (grade : Nat → Nat)
    (n : Nat) (seen : n ∈ names) :
    (names.map (fun k => (k, grade k))).lookup n = some (grade n) := by
  induction names with
  | nil => simp at seen
  | cons k tail ih =>
    by_cases eq : n = k
    · subst k
      simp
    · have later : n ∈ tail := (List.mem_cons.mp seen).resolve_left eq
      have diff : (n == k) = false := beq_eq_false_iff_ne.mpr eq
      simp [List.lookup, diff, ih later]

theorem sparse_encoding_preserves_the_exact_historical_check511
    (s : Raw511) (site : Nat) (w : ExactEscapeWire) :
    checkSparseOldEscape511 s site (sparseOfHistory511 s site w) =
      checkExactEscape s site w := by
  change checkEscapeByRankLookup511 s site (sparseOfHistory511 s site w).lookup w.palette =
    checkEscapeByRankLookup511 s site (rank w.ranks) w.palette
  apply historical_escape_checker_only_reads_grades_on_the_exact_raw_support511
  intro n used
  have kept : n ∈ (rawNames s site).eraseDups := by simpa using used
  simp [SparseOldEscape511.lookup, sparseOfHistory511, lookup_mapped_grade511 _ _ _ kept]

theorem expansion_of_any_sparse_certificate_preserves_the_exact_check511
    (s : Raw511) (site : Nat) (w : SparseOldEscape511) :
    checkExactEscape s site (historyOfSparse511 s site w) =
      checkSparseOldEscape511 s site w := by
  change checkEscapeByRankLookup511 s site (rank (historyOfSparse511 s site w).ranks) w.palette =
    checkEscapeByRankLookup511 s site w.lookup w.palette
  apply historical_escape_checker_only_reads_grades_on_the_exact_raw_support511
  intro n used
  have below : n < rawLimit s site := mem_below_cap446 used
  simp [rank, historyOfSparse511, below]

theorem existence_of_a_sparse_escape_is_exactly_historical_witness_existence511
    (s : Raw511) (site : Nat) :
    (∃ w, checkSparseOldEscape511 s site w = true) ↔
      (∃ w, checkExactEscape s site w = true) := by
  constructor
  · rintro ⟨w, yes⟩
    exact ⟨historyOfSparse511 s site w,
      (expansion_of_any_sparse_certificate_preserves_the_exact_check511 s site w).trans yes⟩
  · rintro ⟨w, yes⟩
    exact ⟨sparseOfHistory511 s site w,
      (sparse_encoding_preserves_the_exact_historical_check511 s site w).trans yes⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
