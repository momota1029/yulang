import Yulang.I146C700Conformance
import Yulang.I146ActualResidualCompositionC700
import Yulang.I146ActualSelfReadbackC701
import Yulang.I146HigherPayloadLayerC701
import Yulang.I146JointLexicalWalkC701
import Yulang.I146OutwardRelocationTrialC700
import Yulang.I146CompoundGuardWalkC702
import Yulang.I146OpenRecordClosureReadbackC702
import Yulang.I146RecordEscapePublicC702

/-! I-145/I-146 の14対照を、同じ名前解決済み AST のまま各経路に渡す。
    読戻しが返るかどうかを観測する。モデル比較の定理は README に挙げる。 -/

namespace C702Audit

open Yulang
open I144
open C690.Fragment (Program)
open C690.Interface (Outcome)
open I146.C698.Shared (Readback)
open I146.C698.Shared.Assembly (Port)
open I146.C700.Certified (Layer advance assembled prepare)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

/-- The 13 controls in `stated_candidates`, followed by I-146's callback.
    `badCallee` is the negative control. Both relay obligations use `echo`. -/
def controls : List (String × Program 1 1) :=
  [("echo", .ground C690.Controls.echo),
   ("send", .family C690.Controls.send),
   ("strip", .ground C690.Controls.strip),
   ("strip2", .ground C690.Controls.strip2),
   ("both", .ground C690.Controls.both),
   ("one", .ground C690.Controls.one),
   ("field", .ground C690.Controls.field),
   ("branchPair", .ground C690.Controls.branchPair),
   ("polyId", .ground I145.C696.Controls.polyId),
   ("escaping", C692.PolyControls.escaping),
   ("capturedRecord", C693.Structural.RecordGap.program),
   ("recordChoice", .ground I145.C696.Controls.recordChoice),
   ("badCallee", .ground I145.C696.Controls.badCallee),
   ("run", .family I146.C698.Shared.Assembly.explicitStop)]

private abbrev Observer := Program 1 1 → Char

private def shows (f : Program 1 1 → Option (Readback (Port 1))) : Observer :=
  fun i => if (f i).isSome then '+' else '.'

private def groundOnly (f : I142.C677.Input 1 → Option (Readback (Port 1))) : Observer
  | .ground i => if (f i).isSome then '+' else '.'
  | .family _ => '-'

private def familyOnly (f : I143.C689.SymbolicEntry.Input 1 → Option (Readback (Port 1))) :
    Observer
  | .ground _ => '-'
  | .family i => if (f i).isSome then '+' else '.'

private def outcome {i : Program 1 1} : Outcome i → Char
  | .returned _ => '+'
  | .deferred _ => '.'
  | .rejected _ => 'R'

private def prepared (layer : Layer) : Observer :=
  fun i => outcome (advance layer i (prepare i))

/-- Observations by entry name. `+` is checked/returned, `.` is none or
    deferred, `-` is the other AST domain, and `R` is certified rejection. -/
def observations : List (String × String) :=
  let readers : List (String × Observer) :=
    [("698 presentation", familyOnly fun i =>
       I146.C698.Shared.Assembly.presentation i.table i.ast),
     ("698 programDisplay", shows I146.C698.Shared.Assembly.programDisplay),
     ("698 combinedDisplay", shows I146.C698.Shared.Assembly.combinedDisplay),
     ("698 auditedDisplay", shows I146.C698.Shared.Assembly.auditedDisplay),
     ("699 continuationDisplay", shows I146.C699.Local.continuationDisplay),
     ("699 correlatedDisplay", shows I146.C699.Local.correlatedDisplay),
     ("699 restrictedDisplay", shows I146.C699.Local.Monomorphic.restrictedDisplay),
     ("699 normalizedDisplay", shows I146.C699.Local.Lexical.normalizedDisplay),
     ("699 seedDisplay", shows I146.C699.Local.Seed.seedDisplay),
     ("699 covariantDisplay", shows I146.C699.Local.Seed.Covariant.covariantDisplay),
     ("699 ScalarLambda.display", shows I146.C699.Local.ScalarLambda.display),
     ("699 unifiedDisplay", shows I146.C699.Local.ClosedHigher.unifiedDisplay),
     ("700 BoolLedger.display", shows I146.C700.BoolLedger.display),
     ("700 constrainedDisplay", shows I146.C700.BoolLedger.constrainedDisplay),
     ("700 productDisplay", shows I146.C700.ProductCapture.productDisplay),
     ("700 Wide.display", shows I146.C700.Wide.display),
     ("700 dataReadback", groundOnly I146.C700.Profile.dataReadback),
     ("700 dataFirst", shows I146.C700.Profile.dataFirst),
     ("700 trialDisplay", shows I146.C700.Relocation.trialDisplay),
     ("700 assembled dataLayer", fun i => outcome (assembled I146.C700.Certified.dataLayer i)),
     ("700 advance dataLayer", prepared I146.C700.Certified.dataLayer),
     ("701 retainedDisplay", groundOnly I146.C701.Walk.retainedDisplay),
     ("701 preview", shows I146.C701.Walk.preview),
     ("701 positiveReadback", groundOnly I146.C701.Covariant.positiveReadback),
     ("701 signedReadback", groundOnly I146.C701.Signed.Higher.signedReadback),
     ("701 Joint.display", groundOnly I146.C701.Joint.display),
     ("701 advance treeLayer", prepared I146.C701.TreeModel.treeLayer),
     ("701 advance dataAndSelf", prepared I146.C701.TreeModel.dataAndSelf),
     ("701 advance familyLayer", prepared I146.C701.FamilyData.familyLayer),
     ("701 advance certifiedSlices", prepared I146.C701.FamilyData.certifiedSlices),
     ("701 advance expandedSlices", prepared I146.C701.FamilyData.expandedSlices),
     ("701 advance richerFamilySlices", prepared I146.C701.Send.richerFamilySlices),
     ("701 advance positiveLayer", prepared I146.C701.Covariant.Data.positiveLayer),
     ("701 advance checkedSubfragments", prepared I146.C701.Covariant.Data.checkedSubfragments),
     ("701 advance higherPayloadLayer", prepared I146.C701.Signed.Higher.higherPayloadLayer),
     ("701 advance knownSlices", prepared I146.C701.Signed.Higher.knownSlices),
     ("702 Guard.display", groundOnly I146.C702.Guard.display),
     ("702 compoundDisplay", groundOnly I146.C702.Guard.Compound.compoundDisplay),
     ("702 repairedReadback", familyOnly fun i =>
       I146.C702.Records.Open.repairedReadback i.table i.ast),
     ("702 afterWidthReadback", familyOnly fun i =>
       I146.C702.Records.Policy.afterWidthReadback i.table i.ast)]
  readers.map fun (label,read) => (label,String.ofList (controls.map (read ∘ Prod.snd)))

#guard observations.any (· == ("700 dataFirst", "++++++++++++.+"))
#guard observations.any (· == ("701 advance knownSlices", ".+...+++...+R+"))
#guard observations.any (· == ("702 afterWidthReadback", "-+-------++--."))

#eval observations

end C702Audit
