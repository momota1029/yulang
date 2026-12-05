import FallbackExtension657
import FallbackMemberActual657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Fallback

theorem original_extended_fallback_literal657 :
    runExtendedFallback657 files q = some (.literalFallback (.kept rowHead) (some exactMember)) := by
  obtain ⟨fallback,old⟩ := fallback_from_actual_files657
  simp [runExtendedFallback657,old,fallback,fallback_member_read_from_actual_files657]

theorem original_extended_fallback_written657 :
    ExtendedFallbackWritten657 files q (.literalFallback (.kept rowHead) (some exactMember)) :=
  (extended_fallback_exact657 _ _ _).mp original_extended_fallback_literal657

#print axioms original_extended_fallback_literal657
#print axioms original_extended_fallback_written657
end C657Fallback
