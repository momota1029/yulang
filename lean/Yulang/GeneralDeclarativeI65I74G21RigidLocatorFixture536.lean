import Yulang.GeneralDeclarativeI65I74G21RigidChildLocator536
import Yulang.GeneralDeclarativeI65I74G21RawFrontierFixture536
import Yulang.GeneralDeclarativeI65I74G21DiscoveryNeedsGeometry536

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace Yulang.G21OriginalKind535.Actual

open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions graphOf readTermAt)
open GeneralDeclarativeI65.I72.ObservationRawAlias471 (ClassWire)
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def realNamedChildClass536 : ClassWire := ⟨[(15,.same)],safeRigid⟩
def namedPositions536 : Positions 2 :=
  ⟨#v[⟨.logical 1,0⟩,⟨.logical 15,1⟩],[],#v[literalClass536,realNamedChildClass536]⟩

theorem existing_named_rigid_child_can_be_located_without_faking_the_old_parent_hop536 :
    readRigidChildLocation536 rawProjectionState q ok Fixture.complete namedPositions536 0 3 = some (.int,1) ∧
    readRigidChildLocation536 rawProjectionState q ok Fixture.complete namedPositions536 0 2 = none ∧
    readTermAt rawProjectionState namedPositions536 1 = some (.primitive (.scalar .int) []) ∧
    graphOf rawProjectionState namedPositions536 0 = .unresolved := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def literalInlineInt536 : Expr := .primitive (.scalar .int) []
def inlineRawParent536 : Equation :=
  ⟨1,.nominal 9 [.variable 5,.variable 11,.variable 12,literalInlineInt536]⟩
def inlineState536 := replaceOrdinary536 rawProjectionState
  { rawProjectionState.current.ordinary with equations := [inlineRawParent536,rawLeaf] }
def inlinePositions536 : Positions 2 :=
  ⟨#v[⟨.logical 1,0⟩,⟨.rowPos 0 [.argument 3],0⟩],[],#v[literalClass536,literalClass536]⟩

theorem authentic_inline_position_is_locatable_but_not_a_legacy_term_read536 :
    readTermAt inlineState536 inlinePositions536 0 = some inlineRawParent536.right ∧
    readRigidChildLocation536 inlineState536 q ok Fixture.complete inlinePositions536 0 3 = some (.int,1) ∧
    readTermAt inlineState536 inlinePositions536 1 = none := by
  exact ⟨rfl,rfl,rfl⟩

end Yulang.G21OriginalKind535.Actual
