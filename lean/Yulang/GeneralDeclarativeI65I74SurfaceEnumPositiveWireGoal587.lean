import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootMarks587
import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWireGoal585

/-! Frozen next stage: the positive, written enum source produces one
finite packet from its actual Tape. The selected literal child is read
at its own source ordinal, and the wire retains every written mark for
its role, including those not selected. No final C570 runner here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open RecursivePrincipal582.RootRouting584 (WirePacket)
open RawHandoff578 (atWrittenRoot)

def ExactEnumPositiveWire587 (f : File) (q : Nat) (c : Call) (root : Nat)
    (packet : Packet) (report : SelectedReport) (wire : SurfaceWire) : Prop :=
  ∃ (t : Tape) (p : TypedPrefix) (st : Stage) (out : EnumRouting) (sel : Election),
    Emit574.emit f q = some t ∧ Lower576.lower t = some p ∧ Lower578.lower t = some st ∧
    ExactStage f q c p st ∧ routeWrittenEnum587 t = some out ∧ out.elected = some sel ∧
    packet.problem = atWrittenRoot p st root ∧ SamePacket f q c packet ∧
    ExactSelectedReport f c sel report.dictionary report ∧
    ReadsProblem packet.problem q report wire ∧ ReadsMarks f c sel wire ∧
    wire.rootOrdinal = sel.rootOrdinal ∧ wire.childOrdinal = sel.childOrdinal ∧
    wire.receiverRowOrdinal = 0 ∧ wire.rawAddresses = st.equationSeeds.map RawEquationSeed.ordinal ∧
    wire.rootMarks = out.rows.map readEnumMark587 ∧ wire.steps = [] ∧
    match sel.childOrdinal with
    | none => wire.childMarks = []
    | some j => ∃ row ∈ out.rows, ∃ b : ChildRows,
        row.ordinal = sel.rootOrdinal ∧ row.offer = .applicable (some j) ∧ row.child = some b ∧
        wire.childMarks = b.rows.map (fun r => (r.ordinal,r.mark))

def ScopedEnumPositiveWireGoal587 : Prop :=
  ∃ (make : File → Nat → Option WirePacket)
    (guard : File → Nat → SelectedReport → SurfaceWire → Bool),
    (∀ (f : File) (q root : Nat) (c : Call) (rn name tag : String),
      SyntaxScope f → CallAt f q c → RootRole f c root rn → c.item.value = .variant name tag →
      ∀ packet report wire, make f q = some (packet,report,wire) →
        ExactEnumPositiveWire587 f q c root packet report wire) ∧
    (∀ (f : File) (q root : Nat) (c : Call) (rn name tag : String)
        (d : CommonRoleOutermostResolver.Dictionary),
      SyntaxScope f → CallAt f q c → RootRole f c root rn → c.item.value = .variant name tag →
      SelectsDictionary f c d →
      ∃ packet report wire, make f q = some (packet,report,wire) ∧
        report.dictionary = d ∧ guard f q report wire = true) ∧
    (∀ f q report wire, guard f q report wire = true ↔
      ∃ packet, make f q = some (packet,report,wire))

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
