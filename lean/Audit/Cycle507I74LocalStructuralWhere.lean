import Yulang.GeneralDeclarativeI65I74OriginalWhereClause507
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 50000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.LocalStructuralAudit507
open Fixture500
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

def lowerCaseRows507 : List Equation :=
  [⟨600,.record 20 (.variable 987) (.variable 2)⟩,
   ⟨600,.record 20 (.variable 1) (.variable 2)⟩,
   ⟨601,.record 20 (.variable 4) (.variable 5)⟩,
   ⟨602,.record 20 (.variable 7) (.variable 8)⟩,
   ⟨800,.nominal 9 [.variable 4,.variable 5]⟩,
   ⟨801,.primitive .pair [.variable 4,.variable 5]⟩,
   ⟨802,.nominal 9 [.variable 5,.variable 4]⟩]

def localStructuralExample507 : GeneralDeclarativeHead320.State :=
  { ordinary500 .none with equations := lowerCaseRows507 ++ (ordinary500 .none).equations }

def tableReadAudit507 (m : Mode) (n : Nat) (e : Expr) : Option G06ReadWire499 :=
  localStructuralWire507 localStructuralExample507 (originalIndexedBoundTable506 localStructuralExample507)
    capture500 m n e

def physicalRootIndex507 : G06ReadWire499 → Option Nat
  | .capture _ _ => none
  | .unary ix _ _ | .binary ix _ _ _ _ | .app ix _ => some ix

theorem fixed_read_skips_structurally_matching_row_with_no_lexical_path507 :
    (tableReadAudit507 .lower 600 (.record 20 (.variable 14) (.variable 8))).bind physicalRootIndex507 = some 1 := by
  decide +kernel

theorem nominal_forces_actual_inside_but_primitive_keeps_outer_mode507 :
    (tableReadAudit507 .lower 800 (.nominal 9 [.variable 14,.variable 8])).isSome = true ∧
    (tableReadAudit507 .lower 801 (.primitive .pair [.variable 14,.variable 8])).isSome = false ∧
    (tableReadAudit507 .actual 801 (.primitive .pair [.variable 14,.variable 8])).isSome = true ∧
    (tableReadAudit507 .lower 802 (.nominal 9 [.variable 14,.variable 8])).isSome = false := by
  decide +kernel

def realCompoundRead507 (s : GeneralDeclarativeHead320.State) : Option G06WhereWire499 :=
  let cur := (example500 .none).old.state.core.current
  findOriginalWhereArg507 s (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) capture500 ⟨600,601,602⟩
    (.record 20 (.var 14) (.var 8))

def removeWhereUpperRow507 : GeneralDeclarativeHead320.State :=
  let target : Equation := ⟨602,.record 20 (.variable 7) (.variable 8)⟩
  { localStructuralExample507 with
    equations := localStructuralExample507.equations.filter fun e => decide (e ≠ target) }

def removeWhereLexicalBound507 : GeneralDeclarativeHead320.State :=
  { localStructuralExample507 with normal :=
    {localStructuralExample507.normal with intervals := localStructuralExample507.normal.intervals.erase (2,5)} }

theorem full_where_reader_requires_the_three_old_locations_and_both_binder_intervals507 :
    (realCompoundRead507 localStructuralExample507).isSome = true ∧
    (realCompoundRead507 removeWhereUpperRow507).isSome = false ∧
    (realCompoundRead507 removeWhereLexicalBound507).isSome = false := by
  decide +kernel

#print axioms first_checked_old_wire_finds_any_checked_candidate507
#print axioms local_structural_wire_always_passes_old_checker507
#print axioms local_structural_forest_passes_with_its_actual_names507
#print axioms local_structural_search_covers_any_original_checked_wire507
#print axioms local_structural_search_covers_any_original_checked_forest507
#print axioms local_structural_producer_is_exact_for_the_old_read507
#print axioms shared_table_finds_identical_ordered_tracks507
#print axioms fixed_read_skips_structurally_matching_row_with_no_lexical_path507
#print axioms nominal_forces_actual_inside_but_primitive_keeps_outer_mode507
#print axioms full_where_reader_requires_the_three_old_locations_and_both_binder_intervals507

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.LocalStructuralAudit507
