import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Proof651
import Yulang.GeneralDeclarativeI65I74SurfaceA2I133FullInert650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

theorem replace_unloaded_occurrence_equal651 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    runPilot651 (replacePayload files path bytes) q = runPilot651 files q := by
  have original := (lexical_pack_exact files q p).mpr ⟨e,loaded,packed⟩
  have changed := (lexical_pack_exact (replacePayload files path bytes) q p).mpr
    ⟨e,replace_unloaded_entry_written files q.path path e bytes loaded outside,packed⟩
  have located : p.call.path = q.path := by
    obtain ⟨sc,_,_,_,_,_,_,fixed⟩ := packed
    rw [fixed]
    rfl
  have untouched : path ≠ p.call.path := by simpa only [located] using outside.1
  have gate : occurrenceGuard (replacePayload files path bytes) q = occurrenceGuard files q := by
    simp only [occurrenceGuard,original,changed,Option.any,readOccurrence,
      replaced_other_path_filter _ _ _ _ untouched]
  simp only [runPilot651,replace_unloaded_full_pilot_equal650 _ _ _ _ _ _ _ loaded packed roster outside,gate]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
