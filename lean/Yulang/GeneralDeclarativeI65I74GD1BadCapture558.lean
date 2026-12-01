import Yulang.GeneralDeclarativeI65I74GD1FixedGoal557

namespace Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557

open GeneralDeclarationPatterns
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (Current authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralSourceMetadataBundle291 (SourceBundle)

def readBadCapture558 (wire : BadCaptureWire) (key : Nat) : Pattern :=
  ((wire.captureTable.find? fun entry => entry.1 == key).map Prod.snd).getD (.var key)

/-- Authenticate both original ordinals, check the exact literal support,
and compare the same two written arguments after the supplied substitution. -/
def verifyBadCapture558 (src : SourceBundle) (d : Declaration) (wire : BadCaptureWire) : Bool :=
  decide (src.declarations[wire.declarationOrdinal]? = some d) &&
    match d.requirements[wire.clauseOrdinal]? with
    | none => false
    | some child =>
      decide (wire.captureTable.map Prod.fst = ClauseCaptureSupport d child) &&
        !(checkSmaller (substArgs (readBadCapture558 wire) d.head)
          (substArgs (readBadCapture558 wire) child.arguments))

private theorem checkSmaller_false_iff558 (a b : List Pattern) :
    checkSmaller a b = false ↔ ¬ Smaller a b := by
  rw [Bool.eq_false_iff]
  exact not_congr (checkSmaller_exact a b)

theorem verify_bad_capture_exact558 (cur : Current) (d : Declaration) (wire : BadCaptureWire) :
    verifyBadCapture558 cur.environment.source d wire = true ↔
      OriginalBadCapture cur d wire := by
  unfold verifyBadCapture558 OriginalBadCapture
  change _ ↔ (cur.environment.source.declarations[wire.declarationOrdinal]? = some d ∧ _)
  cases h : d.requirements[wire.clauseOrdinal]? with
  | none => simp
  | some child =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have flip (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
    constructor
    · rintro ⟨row, support, failed⟩
      exact ⟨row, child, rfl, support,
        (checkSmaller_false_iff558 _ _).mp ((flip _).mp failed)⟩
    · rintro ⟨row, other, found, support, failed⟩
      have same := Option.some.inj found
      subst other
      exact ⟨row, support, (flip _).mpr ((checkSmaller_false_iff558 _ _).mpr failed)⟩

theorem original_bad_capture_refutes_ready558 {cur : Current} {d : Declaration}
    {wire : BadCaptureWire} (bad : OriginalBadCapture cur d wire) :
    ¬ DeclarationReady (authoredRegistry cur) d := by
  rintro ready
  obtain ⟨_,child,original,_,failure⟩ := bad
  have occurs : child ∈ d.requirements := List.mem_of_getElem? original
  exact failure ((ready.descent child occurs).2 (readBadCapture558 wire))

theorem verify_bad_capture_section558 (cur : Current) (d : Declaration) (wire : BadCaptureWire) :
    (verifyBadCapture558 cur.environment.source d wire = true ↔ OriginalBadCapture cur d wire) ∧
    (verifyBadCapture558 cur.environment.source d wire = true →
      ¬ DeclarationReady (authoredRegistry cur) d) :=
  ⟨verify_bad_capture_exact558 cur d wire,
    fun yes => original_bad_capture_refutes_ready558 ((verify_bad_capture_exact558 cur d wire).mp yes)⟩

end Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557
