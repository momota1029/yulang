import Yulang.GeneralDeclarativeI65I74G21AlignedAlternativeCoverage537
import Yulang.GeneralDeclarativeI65I74G21FittedRawAlternativeFixture537

set_option maxRecDepth 31000
set_option maxHeartbeats 18000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open CommonDeclaredNominalInspection (Kind)
open Yulang.QuotientObservation471 (Wire)

def primaryEdges537 : List (Kind × Fin 5) :=
  [(.row,2),(.value,1),(.row,3),(.value,4)]

def exactAltWire537 : AlternativeWire537 5 :=
  ⟨3,[2,0,3,4],[(1,0),(1,1),(2,2),(3,3),(4,4)]⟩

def exactAltWires537 (i : Fin 5) : List (AlternativeWire537 5) :=
  if i = 0 then [exactAltWire537] else []

theorem exact_ordinary_alternative_passes_but_wrong_row_target_and_equality_fail537 :
    let check := checkOwnedAlternative537 withUncoveredAlternative537.current.ordinary
      1 (exactClass537 1) mixedGraphTable537 9 primaryEdges537
    check exactAltWire537 = true ∧
      check {exactAltWire537 with rawOrdinal := 1} = false ∧
      check {exactAltWire537 with childTargets := [2,2,3,4]} = false ∧
      check {exactAltWire537 with same := [(1,1),(2,2),(3,3),(4,4)]} = false := by
  decide +kernel

theorem exact_alignment_recovers_all_source_definitions_not_just_the_first537 :
    checkSourceTableWithAlt537 withUncoveredAlternative537 positions537 mixedGraphTable537
      mixedNodeWires537 exactAltWires537 = true ∧
    checkSourceTableWithAlt537 withUncoveredAlternative537 positions537 mixedGraphTable537
      mixedNodeWires537 (fun _ => []) = false := by
  decide +kernel

theorem recovered_alternative_has_root_return_and_proper_ground_nonreturn537 :
    (∃ (k : Nat) (w : Wire 5 k), replaySourceTableWithAlt537 withUncoveredAlternative537
      positions537 mixedGraphTable537 mixedNodeWires537 exactAltWires537 0 w = some true) ∧
    (∃ (k : Nat) (w : Wire 5 k), replaySourceTableWithAlt537 withUncoveredAlternative537
      positions537 mixedGraphTable537 mixedNodeWires537 exactAltWires537 4 w = some false) := by
  have verified := exact_alignment_recovers_all_source_definitions_not_just_the_first537.1
  have root := completed_alternative_table_replays_the_same_independently_checked_quotient537 verified 0
  have leaf := completed_alternative_table_replays_the_same_independently_checked_quotient537 verified 4
  exact ⟨root.1.mpr original_structural_root_returns_but_inspected_int_leaf_does_not537.1,
    leaf.2.mpr original_structural_root_returns_but_inspected_int_leaf_does_not537.2.2.2⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
