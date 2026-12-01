import Yulang.GeneralDeclarativeI65I74G07SparseRankBoundary511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessRank350 (atom)
open GeneralDeclarativeGraphRows321 (shapeOf)
open SplitEscape446 (rawNames writeNames boundAtomNames flatEnd shapeChildren)
open List410 (aliasRanks aliasRow exactShapeEscape colour)

def checkEscapeByRankLookup511 (s : Raw511) (site : Nat) (grade : Nat → Nat)
    (palette : List Nat) : Bool :=
  aliasRanks s grade && decide (colour palette (grade site) = 0) &&
    s.equations.all (exactShapeEscape (colour palette ∘ grade))

private theorem all_congr_for_members511 {A : Type} (ls : List A) (a b : A → Bool)
    (eq : ∀ x ∈ ls, a x = b x) : ls.all a = ls.all b := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun aTrue x seen => (eq x seen) ▸ aTrue x seen,fun bTrue x seen => (eq x seen).symm ▸ bTrue x seen⟩

theorem bound_atom_name_is_in_actual_raw_rank_support511 {s : Raw511} {site : Nat}
    {a : PresenceNormalForm.Atom Nat} (used : a ∈ s.normal.ordinary) {n : Nat} (inside : n ∈ boundAtomNames a) :
    n ∈ rawNames s site :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,used,inside⟩))

theorem bound_interval_name_is_in_actual_raw_rank_support511 {s : Raw511} {site : Nat}
    {e : Nat × Nat} (used : e ∈ s.normal.intervals) {n : Nat} (inside : n ∈ [e.1,e.2]) :
    n ∈ rawNames s site :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨e,used,inside⟩)))

theorem equation_name_is_in_actual_raw_rank_support511 {s : Raw511} {site : Nat}
    {e : Equation} (used : e ∈ s.equations) {n : Nat} (inside : n ∈ writeNames e) :
    n ∈ rawNames s site :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e,used,inside⟩)))

theorem historical_escape_checker_only_reads_grades_on_the_exact_raw_support511
    (s : Raw511) (site : Nat) (palette : List Nat) (first second : Nat → Nat)
    (equal : ∀ n ∈ rawNames s site, first n = second n) :
    checkEscapeByRankLookup511 s site first palette = checkEscapeByRankLookup511 s site second palette := by
  have atRoot := equal site List.mem_cons_self
  have atoms : s.normal.ordinary.all (atom first) = s.normal.ordinary.all (atom second) := by
    apply all_congr_for_members511
    intro fact used
    cases fact with
    | rowLe => rfl
    | tyLe lo hi =>
      cases lo <;> cases hi <;> try rfl
      next a b =>
        have atA := equal a (bound_atom_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
        have atB := equal b (bound_atom_name_is_in_actual_raw_rank_support511 used
          (List.mem_cons_of_mem _ List.mem_cons_self))
        simp [atom,atA,atB]
  have intervals : (s.normal.intervals.all fun e => decide (first e.1 ≤ first e.2)) =
      s.normal.intervals.all (fun e => decide (second e.1 ≤ second e.2)) := by
    apply all_congr_for_members511
    intro edge used
    have atA := equal edge.1 (bound_interval_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
    have atB := equal edge.2 (bound_interval_name_is_in_actual_raw_rank_support511 used
      (List.mem_cons_of_mem _ List.mem_cons_self))
    simp [atA,atB]
  have aliases : s.equations.all (aliasRow first) = s.equations.all (aliasRow second) := by
    apply all_congr_for_members511
    intro row used
    cases seen : row.right <;> try simp [aliasRow,seen]
    next n =>
      have atLeft := equal row.left (equation_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
      have atRight := equal n (equation_name_is_in_actual_raw_rank_support511 used
        (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [flatEnd,seen]))))
      simp [atLeft,atRight]
  have shapes : s.equations.all (exactShapeEscape (colour palette ∘ first)) =
      s.equations.all (exactShapeEscape (colour palette ∘ second)) := by
    apply all_congr_for_members511
    intro row used
    have atLeft := equal row.left (equation_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
    unfold exactShapeEscape
    cases seen : shapeOf row.right with
    | none => rfl
    | some shape =>
      simp only [Function.comp_apply,atLeft]
      split
      · apply all_congr_for_members511
        intro child present
        have atChild := equal child (equation_name_is_in_actual_raw_rank_support511 used
          (List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa [shapeChildren,seen] using present))))
        simp [atChild]
      · rfl
  unfold checkEscapeByRankLookup511 aliasRanks
  rw [atRoot,atoms,intervals,aliases,shapes]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
