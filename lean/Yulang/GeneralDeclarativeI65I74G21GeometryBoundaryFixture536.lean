import Yulang.GeneralDeclarativeI65I74G21OpenGeometryBoundary536

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
namespace Yulang.G21OriginalKind535.Actual

open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions readTermAt graphOf)
open GeneralDeclarativeI65.I72.ObservationRawAlias471 (ClassWire)
open GeneralDeclarativeI65.I72.AuthoredInspectQuery456 (compileQuery)
open GeneralDeclarationPatterns (normalize)
open Yulang.QuotientObservation471 (Wire replay)

def irrelevantRowPositionClass : ClassWire := ⟨[],⟨[],[]⟩⟩
def actualRawPositions536 : Positions 2 :=
  ⟨#v[⟨.rowPos 0 [],0⟩,⟨.rowPos 1 [],1⟩],[],
    #v[irrelevantRowPositionClass,irrelevantRowPositionClass]⟩

theorem direct_merged_parent_is_readable_as_raw_row_but_old_graph_cannot_describe_it536 :
    projectOriginalMixedHead rawProjectionState q ok Fixture.complete = some projected ∧
    compileQuery rawProjectionState (normalize fullPattern) = none ∧
    readTermAt rawProjectionState actualRawPositions536 0 = some rawParent.right ∧
    graphOf rawProjectionState actualRawPositions536 0 = .unresolved ∧
    graphOf rawProjectionState actualRawPositions536 1 =
      .scalar (CommonRoleScalarSourceInspection.code .int) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem the_actual_unresolved_parent_cannot_be_papered_over_with_an_old_whole_quotient536
    {k : Nat} (packet : Wire 2 k) :
    replay (graphOf rawProjectionState actualRawPositions536) 1 packet = none :=
  unresolved_legacy_nonunary_node_blocks_every_exact_old_quotient_receipt536
    (j:=0) (key:=9) (cs:=[.variable 5,.variable 11,.variable 12,.variable 15])
    (by rfl) (by decide) 1 packet

end Yulang.G21OriginalKind535.Actual
