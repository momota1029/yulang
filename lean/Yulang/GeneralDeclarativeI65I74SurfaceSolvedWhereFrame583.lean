import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereGoal583
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereFrame580

/-! A witness for the future solved probe can be transported to the
existing *pending* original context without choosing a candidate or
rewriting the raw bounds. This lemma does not produce a solved probe. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open S3 S3.NominalWhere579 Frame580 RawHandoff578
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open SourceSupport502 (OriginalRequest502)

theorem a_solved_probe_retains_the_exact_original_pending_parent
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {s : Stage}
    {i : Nat} {n : String} {a : ValueComponent} {inferred : Scheme} {b : Probe}
    (sc : SyntaxScope f) (ep : ExactPrefix f q c t p) (es : ExactStage f q c p s)
    (uniqueWrittenRoot : RootRole f c i n) (probe : WrittenProbe f q c a inferred b) :
    let problem := atWrittenRoot p s i
    ∃ frame : AuthoredBodyFrame393 problem.old.state.core problem.old.root,
      frame.ordinal = b.receipt.parent.registryOrdinal ∧
      frame.decl.id = key b.receipt.parent.source ∧
      frame.decl.requirements = [exactClause b.receipt] ∧
      frame.input b.receipt.parent.binderKey = pointCapture b.fromSlot ∧
      frameWhereKids400 frame = [provisionalChildRequest b.receipt] ∧
      OriginalRequest502 problem.old.state problem.old.root (provisionalChildRequest b.receipt) := by
  obtain ⟨frame,ord,id,_,clause,capture,request,has⟩ :=
    original_receipt_has_an_actual_frame sc ep es uniqueWrittenRoot probe.1
  exact ⟨frame,ord,id,clause,capture.trans (congrArg pointCapture probe.2.1.symm),request,has⟩

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
