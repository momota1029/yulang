import Yulang.StructuralDispatch

/-!
# Executable decisions on finite types with signed rows

The general comparison and its rule-by-rule specification are in
StructuralReference. This module provides the signed entry points.
-/

namespace Yulang.StructuralDecisions

/-- Include products, tags and arrows because the first union against
an intersection may be nested below a constructor. -/
def grouped : SignedStructural.Ty n Key → SignedStructural.Ty n Key → Bool
  | .bottom, _ | _, .top => false
  | .union .., _ | _, .inter .. | .pair .., .pair ..
  | .variant .., .variant .. | .arrow .., .arrow .. => true
  | _, _ => false

/-- First allow seven focused visits (a full two-by-two comparison
of primitive leaves). Only larger comparisons pay for the adaptive
scheduler. The cutoff affects the strategy alone. -/
def checkSigned [DecidableEq Key] (source target : SignedStructural.Ty n Key) : Bool :=
  if grouped source target then
    match Focus.scan Focus.probe source target 7 with
    | some (answer, _) => answer
    | none => (Batch.choose source target 15).run source target
  else Focus.scan Focus.plain source target

theorem checkSigned_exact [DecidableEq Key] (source target : SignedStructural.Ty n Key) :
    checkSigned source target = true ↔ SignedStructural.Subtype source target := by
  unfold checkSigned
  split
  · rw [Focus.probe_exact]
    split
    · rename_i eq
      split at eq <;> try contradiction
      cases eq
      rw [Focus.counted_exact]
      exact Focus.scan_plain source target
    · exact Batch.choose_exact source target _
  · exact Focus.scan_plain source target

theorem checkSigned_focus [DecidableEq Key] (source target : SignedStructural.Ty n Key) :
    checkSigned source target = Focus.scan Focus.plain source target := by
  rw [Bool.eq_iff_iff, checkSigned_exact, Focus.scan_plain]

theorem checkSigned_reference [DecidableEq Key] (source target : SignedStructural.Ty n Key) :
    checkSigned source target = check signedRowCheck source target := by
  rw [Bool.eq_iff_iff, checkSigned_exact, check_exact signedRowCheck signedRowCheck_exact
    (fun ab bc o h => bc o (ab o h))]

theorem checkSigned_rejects [DecidableEq Key] (source target : SignedStructural.Ty n Key) :
    checkSigned source target = false ↔ ¬ SignedStructural.Subtype source target := by
  rw [← checkSigned_exact]
  cases checkSigned source target <;> simp

def equivalentSigned [DecidableEq Key] (left right : SignedStructural.Ty n Key) : Bool :=
  checkSigned left right && checkSigned right left

theorem equivalentSigned_exact [DecidableEq Key] (left right : SignedStructural.Ty n Key) :
    equivalentSigned left right = true ↔
      SignedStructural.Subtype left right ∧ SignedStructural.Subtype right left := by
  simp only [equivalentSigned, Bool.and_eq_true, checkSigned_exact]

/-- A computable decision object, obtained from the exact Boolean checker. -/
def decideSigned [DecidableEq Key] (source target : SignedStructural.Ty n Key) :
    Decidable (SignedStructural.Subtype source target) :=
  if accepted : checkSigned source target = true then
    isTrue ((checkSigned_exact source target).mp accepted)
  else isFalse (fun subtype => accepted ((checkSigned_exact source target).mpr subtype))

end Yulang.StructuralDecisions
