import Yulang.I145SyntacticFragmentC696
import Yulang.I144KernelGroundBoundaryC695
import Yulang.I144SingleRepresentativeObstructionC694
import Yulang.I144StructuralRecordGapC693
import Yulang.I144PolyControlsC692
import Yulang.I143PackedRowFixture686
import Yulang.I143NestedActual682

namespace Yulang.I145.C696.Controls
open Yulang.I144
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open C690.Fragment (Program)

def ground (i : Input 1) : Program 1 1 := .ground i

def polyId : Input 1 :=
  ⟨[],[],.letE (.lam (.var 0))
    (.pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool)))⟩

def recordChoice : Input 1 :=
  ⟨[],[],.lam (.branch (.var 0) (.record 7 (.lit .bool) .emptyRecord) .emptyRecord)⟩

def badCallee : Input 1 :=
  ⟨[C690.Controls.echoDecl],[],.handler .all 0 (.request 0 (.lit .bool))
    (.var 0) (.app (.lit .unit) (.var 0))⟩

def capturedRelay : Resolved 1 :=
  .letE (.lit .unit) (.app (.var 2) (.var 1))

def inaccurateRelay : Resolved 1 :=
  .letE (.lit .unit) (.app (.var 1) (.var 0))

theorem captured_relay_is_shifted :
    boundUses 0 1 capturedRelay = ⟨false,false,true⟩ ∧
    boundUses 0 1 inaccurateRelay = ⟨true,false,false⟩ := ⟨rfl,rfl⟩

theorem stipulated_ground :
    ProposedF (ground C690.Controls.echo) ∧
    ProposedF (ground C690.Controls.strip) ∧ ProposedF (ground C690.Controls.strip2) ∧
    ProposedF (ground C690.Controls.both) ∧ ProposedF (ground C690.Controls.one) ∧
    ProposedF (ground C690.Controls.field) ∧ ProposedF (ground C690.Controls.branchPair) ∧
    ProposedF (ground polyId) ∧ ProposedF (ground badCallee) ∧ ProposedF (ground recordChoice) := by
  decide +kernel

theorem stipulated_family :
    ProposedF (Program.family (s := 1) C690.Controls.send) ∧
      ProposedF C692.PolyControls.escaping ∧ ProposedF C693.Structural.RecordGap.program := by
  decide +kernel

theorem original_mixed_guards_are_proper :
    C690.Fragment.F C694.RepresentativeObstruction.program ∧
    ¬ ProposedF C694.RepresentativeObstruction.program ∧
    C690.Fragment.F C695.NestedFinite.program ∧ ¬ ProposedF C695.NestedFinite.program := by
  decide +kernel

theorem explicit_limits :
    ¬ ProposedF (ground Yulang.I143.C682.Actual.actual) ∧
    ¬ ProposedF (ground C690.Controls.unionFixture) ∧
    C690.Fragment.annotation Yulang.I143.C686.RowBoundaryActual.executableRight = false ∧
    C690.Fragment.annotation (.required 7 (.base .bool) : Core.PresenceGeneration.TyTerm Empty) = false ∧
    C690.Fragment.annotation (.recordDefault 7 .emptyRecord (.base .bool) :
      Core.PresenceGeneration.TyTerm Empty) = false := by
  decide +kernel

#guard proposed (ground C690.Controls.echo)
#guard proposed (ground C690.Controls.both)
#guard proposed (ground polyId)
#guard proposed (ground recordChoice)
#guard proposed C692.PolyControls.escaping
#guard proposed C693.Structural.RecordGap.program
#guard !proposed C694.RepresentativeObstruction.program
#guard !proposed C695.NestedFinite.program

end Yulang.I145.C696.Controls
