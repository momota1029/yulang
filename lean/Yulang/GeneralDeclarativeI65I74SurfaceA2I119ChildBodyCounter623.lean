import Yulang.GeneralDeclarativeI65I74SurfaceA2I119CheckGuard623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodyDecode623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodySource623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

theorem all_wires_rejected (w : Wire) :
    checkOriginal positiveBytes 15 exClaim w = false :=
  decoder_then_realization_rejects623 positive_assembled_bytes622 rejected_realization exClaim w

/-- The immutable C622 positive direction is false. This is a mismatch
of the scoped declarative premises and checker, not a compiler claim. -/
theorem frozen_positive_has_counterexample : ¬ ScopedCanonicalSingleReleaseI119 := by
  intro h
  obtain ⟨w, _, hcheck⟩ :=
    (h positiveBytes 15).1 exFile positive_original_canonical exClaim exReference
      exAuthoredCompletedRelease exOriginalAfterRead
  rw [all_wires_rejected] at hcheck
  contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
