import Yulang.GeneralDeclarativeI65I74I112Cases572

open Yulang.GeneralDeclarativeI65.I72.I112Repair571
open Yulang.GeneralDeclarativeI65.I72.I112Repair571.Positive
open Yulang.GeneralDeclarativeI65.I72.I112Repair571.OldControl

-- The actual C571 tests no longer assume the frozen target as input.
#check apply_actual_group full_original_repair_stage572
#check apply_actual_projection full_original_repair_stage572
#check apply_actual_two_handoffs full_original_repair_stage572
#check apply_actual_G20_result full_original_repair_stage572
#check apply_actual_three_level_G20 full_original_repair_stage572
#check apply_actual_G21_result full_original_repair_stage572
#check apply_actual_G21_lowering full_original_repair_stage572
#check apply_fixed_lowering_to_the_actually_written_other_candidate full_original_repair_stage572

open Yulang.GeneralDeclarativeI65.I72.Checker408 (Result)
open Yulang.CommonRoleOutermostResolver (Tree)

example : checkElectedResult572 resultSource
    {reportOf resultSource with tree := .selected 218 [.selected 58 [],.selected 57 []]} = false := by
  cases h : checkElectedResult572 resultSource
    {reportOf resultSource with tree := .selected 218 [.selected 58 [],.selected 57 []]} with
  | false => rfl
  | true =>
    have same := ((elected_result_checker_reflects_exact_trace_and_children572 resultSource _).mp h).1
    have different : (.selected 218 [.selected 58 [],.selected 57 []] : Tree) ≠
        .selected 218 [.selected 57 [],.selected 58 []] := by
      intro impossible
      have a := (Tree.selected.inj impossible).2
      have b := (List.cons.inj a).1
      exact (show (58 : Nat) ≠ 57 by decide +kernel) (Tree.selected.inj b).1
    exact False.elim (different same)
