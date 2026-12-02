import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootCompleteness585
import Yulang.GeneralDeclarativeI65I74SurfaceS3RawHandoff578

/-! Frozen next boundary, not a theorem of this cycle: a checked finite
wire for the positive recursive source fragment. A physical body and
all root marks come from the same original tape; no caller supplies a
checked table, route, dictionary, trace, or typed snapshot. Keep the old
full C570 statement unchanged. The nonrecursive positive lane and the
dynamic legacy raw read/write checker are not included in this step. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3
open RawHandoff578 (atWrittenRoot)

def ExactRecursivePositiveWire (f : File) (q : Nat) (c : Call) (root : Nat)
    (packet : Packet) (report : SelectedReport) (wire : SurfaceWire) : Prop :=
  ∃ (t : Tape) (p : TypedPrefix) (st : Stage) (out : Routing) (j : Nat),
    Emit574.emit f q = some t ∧ Lower576.lower t = some p ∧ Lower578.lower t = some st ∧
    ExactStage f q c p st ∧ routeWrittenSolvedRoot t = some out ∧
    out.outcome = .uniqueWhereFree j ∧
    packet.problem = atWrittenRoot p st root ∧ SamePacket f q c packet ∧
    ExactSelectedReport f c ⟨j,none⟩ report.dictionary report ∧
    ReadsProblem packet.problem q report wire ∧ ReadsMarks f c ⟨j,none⟩ wire ∧
    wire.rootOrdinal = j ∧ wire.childOrdinal = none ∧
    wire.receiverRowOrdinal = 0 ∧ wire.rawAddresses = st.equationSeeds.map RawEquationSeed.ordinal ∧
    wire.steps = []

abbrev WirePacket := Packet × SelectedReport × SurfaceWire

/-- The maker is complete on the unchanged independent positive
judgment. Soundness uses physical readback and independent selection,
not merely comparison to another Boolean. The guard must re-read the
same file and bind every supplied field by equality to the made report
and wire; agreeing on only the body tag or only the dictionary fails.
The empty steps refer to this output-free finite wire, not a claim
that the legacy dynamic trace is empty. -/
def ScopedRecursivePositiveWireGoal585 : Prop :=
  ∃ (make : File → Nat → Option WirePacket)
    (guard : File → Nat → SelectedReport → SurfaceWire → Bool),
    (∀ (f : File) (q root : Nat) (c : Call) (rn n : String) (arg : Nat),
      SyntaxScope f → CallAt f q c → RootRole f c root rn →
      c.item.value = .recCall n arg →
      ∀ packet report wire, make f q = some (packet,report,wire) →
        ExactRecursivePositiveWire f q c root packet report wire) ∧
    (∀ (f : File) (q root : Nat) (c : Call) (rn n : String) (arg : Nat)
        (d : CommonRoleOutermostResolver.Dictionary),
      SyntaxScope f → CallAt f q c → RootRole f c root rn →
      c.item.value = .recCall n arg → SelectsDictionary f c d →
      ∃ packet report wire, make f q = some (packet,report,wire) ∧
        report.dictionary = d ∧ guard f q report wire = true) ∧
    (∀ f q report wire, guard f q report wire = true ↔
      ∃ packet, make f q = some (packet,report,wire))

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
