import FallbackExtension657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C657Fallback

def previousOnly657 : ExtendedFallback657 → Option FinalView655
  | .previous v => some v
  | .literalFallback _ _ => none

/-- The prototype is fully conservative under erasing the new payload:
not only successes but also every previous absence is recovered exactly. -/
theorem erase_fallback_recovers_previous657 (files : List OriginalFile) (q : OriginalOccurrence) :
    (runExtendedFallback657 files q).bind previousOnly657 = runFinalView655 files q := by
  cases old : runFinalView655 files q with
  | some v => simp [runExtendedFallback657,old,previousOnly657]
  | none =>
    cases role : runClosedLiteralFallback657 files q <;>
      simp [runExtendedFallback657,old,role,previousOnly657]

#print axioms erase_fallback_recovers_previous657
end C657Fallback
