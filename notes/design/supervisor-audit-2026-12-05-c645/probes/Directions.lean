import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Proof645
import Audit.I126C635DirectFixture

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
namespace IndependentC645
open I125Upper643

set_option maxRecDepth 2000

/-- The authored C635 direct-right source in the older role fragment. -/
def directSource : MethodSource643 :=
  .second directRight635 Nested631.proj Nested631.origin (.nominal "rose") directRightShape635

/-- The source exists by authored facts, before asking the checker for any claim. -/
theorem directSourceWritten :
    SourceWritten645 directRight635.emit.toUTF8 directRight635.consumerRow directSource := by
  refine ⟨⟨⟨rfl, direct_right_canonical635.2⟩, ?_, direct_right_written635⟩, trivial⟩
  intro label callee binding h
  change WrittenArg.atom "rose" "one" = WrittenArg.record label callee binding at h
  cases h

/-- Forward produces an exact checked pair. Reverse recovers its source and
answer for those very claims. There is no assumed successful execution. -/
theorem directBothWays :
    ∃ r w, AnswerWritten645 directRight635.emit.toUTF8 directRight635.consumerRow directSource r w ∧
      checkKnown645 directRight635.emit.toUTF8 directRight635.consumerRow r w = true ∧
      ∃ src, SourceWritten645 directRight635.emit.toUTF8 directRight635.consumerRow src ∧
        AnswerWritten645 directRight635.emit.toUTF8 directRight635.consumerRow src r w := by
  let fixed := scoped_known_original_holds645 directRight635.emit.toUTF8 directRight635.consumerRow
  obtain ⟨r,w,answer,checked⟩ := fixed.1 directSource directSourceWritten
  exact ⟨r,w,answer,checked,fixed.2 r w checked⟩

/-- The empty-file reduction is small enough for kernel evaluation. -/
theorem emptyRun : runKnown645 ByteArray.empty 0 = none := by decide +kernel

/-- The false instance excludes every claimed answer and, by forward, every
source witness. Reverse on empty bytes has no possible accepted input. -/
theorem emptyRejectsEveryClaim (r : MethodReport645) (w : MethodWire645) :
    checkKnown645 ByteArray.empty 0 r w = false := by
  unfold checkKnown645
  rw [emptyRun]
  rfl

/-- An empty file cannot satisfy the frozen source relation. -/
theorem emptyHasNoSource (src : MethodSource643) : ¬ SourceWritten645 ByteArray.empty 0 src := by
  intro h
  obtain ⟨r,w,_,checked⟩ := (scoped_known_original_holds645 ByteArray.empty 0).1 src h
  rw [emptyRejectsEveryClaim r w] at checked
  contradiction

/-- Old acceptance gives an old written witness even for the upper
collision and moved defaults. It imposes the original C643 answer only. -/
theorem oldAcceptedHasOldAnswer (bs : ByteArray) (q : Nat) (r : UpperReport) (w : UpperWire)
    (accepted : checkKnown643 bs q (.first r) (.first w) = true) :
    ∃ src, ScopedMethodWritten643 bs q src ∧
      MethodAnswerWritten643 bs q src (.first r) (.first w) :=
  (scoped_known_method_priority_holds643 bs q).2 (.first r) (.first w) accepted

#print axioms directSourceWritten
#print axioms directBothWays
#print axioms emptyRun
#print axioms emptyRejectsEveryClaim
#print axioms emptyHasNoSource
#print axioms oldAcceptedHasOldAnswer

end IndependentC645
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open I125Upper643

/-- Match the checked positive witness to the literal fixture and exercise rejection controls. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected original C635 fixture path")
  let bytes ← IO.FS.readBinFile path
  unless bytes.data == directRight635.emit.toUTF8.data do
    throw (IO.userError "literal file does not match the authored positive witness")
  let some (.role r, .role w) := runKnown645 bytes directRight635.consumerRow
    | throw (IO.userError "positive file missing role result")
  unless checkKnown645 bytes directRight635.consumerRow (.role r) (.role w) &&
      !(checkKnown645 bytes (directRight635.consumerRow + 1) (.role r) (.role w)) &&
      (runKnown645 ByteArray.empty 0).isNone do
    throw (IO.userError "positive, wrong-occurrence or empty runtime comparison failed")
  IO.println "PASS kernel positive and empty negative; original file equals authored emission; wrong occurrence rejected"
