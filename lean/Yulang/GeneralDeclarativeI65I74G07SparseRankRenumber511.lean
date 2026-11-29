import Yulang.GeneralDeclarativeI65I74G07SparseEscapeRepresentation511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeWitnessRank350 (atom)
open GeneralDeclarativeGraphRows321 (shapeOf)
open SplitEscape446 (rawNames writeNames boundAtomNames flatEnd shapeChildren)
open List410 (aliasRanks aliasRow exactShapeEscape colour)

private theorem all_uses_local_comparison511 {A : Type} (ls : List A) (a b : A → Bool)
    (eq : ∀ x ∈ ls, a x = b x) : ls.all a = ls.all b := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun aTrue x seen => (eq x seen) ▸ aTrue x seen,fun bTrue x seen => (eq x seen).symm ▸ bTrue x seen⟩

private theorem decisions_agree_under_iff511 {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) : decide P = decide Q := by
  apply Bool.eq_iff_iff.mpr
  simpa using h

theorem local_grade_order_and_colours_determine_the_historical_boolean511
    (s : Raw511) (site : Nat) (oldPalette newPalette : List Nat) (first second : Nat → Nat)
    (orders : ∀ a b, a ∈ rawNames s site → b ∈ rawNames s site →
      (first a ≤ first b ↔ second a ≤ second b))
    (sides : ∀ n ∈ rawNames s site, colour oldPalette (first n) = colour newPalette (second n)) :
    checkEscapeByRankLookup511 s site first oldPalette =
      checkEscapeByRankLookup511 s site second newPalette := by
  have atRoot := sides site List.mem_cons_self
  have atoms : s.normal.ordinary.all (atom first) = s.normal.ordinary.all (atom second) := by
    apply all_uses_local_comparison511
    intro fact used
    cases fact with
    | rowLe => rfl
    | tyLe lo hi =>
      cases lo <;> cases hi <;> try rfl
      next a b =>
        exact decisions_agree_under_iff511 (orders a b
          (bound_atom_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
          (bound_atom_name_is_in_actual_raw_rank_support511 used
            (List.mem_cons_of_mem _ List.mem_cons_self)))
  have intervals : (s.normal.intervals.all fun e => decide (first e.1 ≤ first e.2)) =
      s.normal.intervals.all (fun e => decide (second e.1 ≤ second e.2)) := by
    apply all_uses_local_comparison511
    intro edge used
    exact decisions_agree_under_iff511 (orders edge.1 edge.2
      (bound_interval_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
      (bound_interval_name_is_in_actual_raw_rank_support511 used
        (List.mem_cons_of_mem _ List.mem_cons_self)))
  have aliases : s.equations.all (aliasRow first) = s.equations.all (aliasRow second) := by
    apply all_uses_local_comparison511
    intro row used
    cases seen : row.right <;> try simp [aliasRow,seen]
    next n =>
      have leftAt : row.left ∈ rawNames s site :=
        equation_name_is_in_actual_raw_rank_support511 used List.mem_cons_self
      have rightAt : n ∈ rawNames s site := equation_name_is_in_actual_raw_rank_support511 used
        (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [flatEnd,seen])))
      exact ⟨fun eq => Nat.le_antisymm
        ((orders _ _ leftAt rightAt).mp (Nat.le_of_eq eq))
        ((orders _ _ rightAt leftAt).mp (Nat.le_of_eq eq.symm)),
        fun eq => Nat.le_antisymm ((orders _ _ leftAt rightAt).mpr (Nat.le_of_eq eq))
        ((orders _ _ rightAt leftAt).mpr (Nat.le_of_eq eq.symm))⟩
  have shapes : s.equations.all (exactShapeEscape (colour oldPalette ∘ first)) =
      s.equations.all (exactShapeEscape (colour newPalette ∘ second)) := by
    apply all_uses_local_comparison511
    intro row used
    have atLeft := sides row.left (equation_name_is_in_actual_raw_rank_support511 used List.mem_cons_self)
    unfold exactShapeEscape
    cases seen : shapeOf row.right with
    | none => rfl
    | some shape =>
      simp only [Function.comp_apply,atLeft]
      split
      · apply all_uses_local_comparison511
        intro child present
        have atChild := sides child (equation_name_is_in_actual_raw_rank_support511 used
          (List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa [shapeChildren,seen] using present))))
        simp [atChild]
      · rfl
  unfold checkEscapeByRankLookup511 aliasRanks
  rw [atRoot,atoms,intervals,aliases,shapes]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
