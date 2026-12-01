import Yulang.GeneralDeclarativeI65I74G21RawFrontier536
import Yulang.GeneralDeclarativeI65I74G21GeometryBoundaryFixture536

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
namespace Yulang.G21OriginalKind535.Actual

open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions Place graphOf readTermAt)
open GeneralDeclarativeI65.I72.ObservationRawAlias471 (ClassWire)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def literalClass536 : ClassWire := ⟨[(1,.same)],safeRoot⟩
def physicalPosition536 (p : Place) (row : Nat) : Positions 1 :=
  ⟨#v[⟨p,row⟩],[],#v[literalClass536]⟩

def logicalInput536 : Positions 1 := physicalPosition536 (.logical 1) 0

def actualFrontier536 : NativeFrontier536 :=
  ⟨9,[.variable 6,.variable 10,.variable 11,.primitive (.scalar .int) []],
    [.variable 5,.variable 11,.variable 12,.variable 15]⟩

theorem exact_existing_raw_lower_frontier_keeps_the_real_rigid_ordinal536 :
    readFlatNativeFrontier536 rawProjectionState q ok Fixture.complete logicalInput536 0 = some actualFrontier536 ∧
    actualFrontier536.projected[3]? = some (.primitive (.scalar .int) []) ∧
    actualFrontier536.actual[3]? = some (.variable 15) ∧
    graphOf rawProjectionState logicalInput536 0 = .unresolved := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem arbitrary_center_upper_or_inline_copy_cannot_substitute_for_the_actual_lower_frontier536 :
    readFlatNativeFrontier536 rawProjectionState q ok Fixture.complete (physicalPosition536 (.logical 3) 0) 0 = none ∧
    readFlatNativeFrontier536 rawProjectionState q ok Fixture.complete (physicalPosition536 (.logical 2) 0) 0 = none ∧
    readTermAt rawProjectionState (physicalPosition536 (.rowPos 0 []) 0) 0 = some rawParent.right ∧
    readFlatNativeFrontier536 rawProjectionState q ok Fixture.complete (physicalPosition536 (.rowPos 0 []) 0) 0 = none ∧
    readFlatNativeFrontier536 rawProjectionState q ok Fixture.complete (physicalPosition536 (.logical 1) 1) 0 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Yulang.G21OriginalKind535.Actual
