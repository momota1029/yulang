import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Compatibility646
import Audit.I132C646Authored
import Audit.I126C635DirectFixture

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
namespace IndependentC646

open I125Upper643

/-- The C635 direct-right example independently provides another authored
source for the C646 role-route theorem. -/
def directSource : MethodSource643 :=
  .second directRight635 Nested631.proj Nested631.origin (.nominal "rose") directRightShape635

/-- The direct-right source satisfies the frozen premises by written syntax. -/
theorem directWritten :
    SourceWritten645 directRight635.emit.toUTF8 directRight635.consumerRow directSource := by
  refine ⟨⟨⟨rfl,direct_right_canonical635.2⟩,?_ ,direct_right_written635⟩,trivial⟩
  intro label callee binding impossible
  change WrittenArg.atom "rose" "one" = WrittenArg.record label callee binding at impossible
  cases impossible

/-- Forward constructs a checked pair from a written source. Reverse
recovers evidence for that exact pair, and report preservation yields an
old accepted wire carrying the very same report. -/
theorem checkedRoundTrip (bs : ByteArray) (q : Nat) (src : MethodSource643)
    (written : SourceWritten645 bs q src) :
    ∃ r w old, AnswerWritten646 bs q src r w ∧ checkKnown646 bs q r w = true ∧
      checkKnown645 bs q r old = true ∧
      ∃ recovered, SourceWritten645 bs q recovered ∧ AnswerWritten646 bs q recovered r w := by
  let proof := scoped_known_original_role_holds646 bs q
  obtain ⟨r,w,answer,accepted⟩ := proof.1 src written
  obtain ⟨old,oldAccepted⟩ := (preserved_reports646 bs q r).mp ⟨w,accepted⟩
  exact ⟨r,w,old,answer,accepted,oldAccepted,proof.2 r w accepted⟩

-- Both source witnesses precede execution. Runtime.lean also compares
-- the entire first authored emission with the original C645 audit blob.
example := checkedRoundTrip _ _ _ late_role_source_written646
example := checkedRoundTrip _ _ _ directWritten

private theorem empty : runKnown646 ByteArray.empty 0 = none := by decide +kernel
private theorem garbage : runKnown646 "garbage\n".toUTF8 0 = none := by decide +kernel
private theorem invalidUTF8 : runKnown646 ⟨#[255,192,0]⟩ 0 = none := by decide +kernel

/-- A kernel-checked absent run excludes every claim and every possible
source witness via the forward implication of the frozen theorem. -/
theorem rejectedBothWays (bs : ByteArray) (q : Nat) (missing : runKnown646 bs q = none) :
    (∀ r w, checkKnown646 bs q r w = false) ∧ ∀ src, ¬ SourceWritten645 bs q src := by
  have reject (r : MethodReport645) (w : MethodWire646) : checkKnown646 bs q r w = false := by
    unfold checkKnown646
    rw [missing]
    rfl
  refine ⟨reject, ?_⟩
  intro src written
  obtain ⟨r,w,_,accepted⟩ := (scoped_known_original_role_holds646 bs q).1 src written
  rw [reject] at accepted
  contradiction

example := rejectedBothWays _ _ empty
example := rejectedBothWays _ _ garbage
example := rejectedBothWays _ _ invalidUTF8

#print axioms scoped_known_original_role_holds646
#print axioms preserved_reports646
#print axioms public_role_physical646
#print axioms checked_role_public_bytes646
#print axioms directWritten
#print axioms checkedRoundTrip
#print axioms empty
#print axioms garbage
#print axioms invalidUTF8
#print axioms rejectedBothWays

end IndependentC646
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
