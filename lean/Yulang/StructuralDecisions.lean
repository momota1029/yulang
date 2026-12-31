import Yulang.StructuralFocusExact

/-!
# Executable decisions on finite types with signed rows

The general comparison and its rule-by-rule specification are in
StructuralReference. This module provides the signed entry points.
-/

namespace Yulang.StructuralDecisions

/-- This entry point needs no supplied subtype relation or row solver. Every
signed occurrence, including negative balances, participates in inclusion. -/
def checkSigned [DecidableEq Key] (source target : SignedStructural.Ty n Key) : Bool :=
  Focus.scan Focus.plain source target

theorem checkSigned_exact [DecidableEq Key] (source target : SignedStructural.Ty n Key) :
    checkSigned source target = true ↔ SignedStructural.Subtype source target :=
  Focus.scan_plain source target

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
