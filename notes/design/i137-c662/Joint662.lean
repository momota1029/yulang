import Geometry662

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661 I137Observer662

/-- The scoped diagnostic and the expected child windows share their
original source and occurrence. The diagnostics cannot choose another
path, another lexical pack, or a different source spelling. -/
theorem diagnosis_predicts_own_windows662 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault)
    (h : checkSealed662 files q (.staticRejected ds) = true) :
    ∃ e, predict662 files q = some e ∧ Predicted662 files q e ∧
      FitsTerminal662 (span662 e.original) e.spans ∧ ds ≠ [] ∧
      ∀ d ∈ ds, FaultWindowsWritten files d := by
  have hw := (diagnostic_exact662 _ _ _).mp h
  obtain ⟨diag,sc⟩ := (diagnostic_seal_same_source _ _ _).mp hw
  obtain ⟨p,s,static,atCall,ne,ordered,windows⟩ := diag
  have source : OccurrenceWritten files q := ⟨p,static.1,atCall⟩
  obtain ⟨e,pr⟩ := (predict_iff_sealed_occurrence _ _).mpr ⟨source,sc⟩
  exact ⟨e,pr,predict_has_original_windows pr,
    prediction_fits_terminal662 files q e pr,ne,windows⟩

/-- Read-only audit conjunction. For a future trusted parser observer,
both the authored diagnostic and recovery-free single ownership must
match. The current artifact does not manufacture such observations. -/
def combinedAudit662 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) (obs : List I137Observer662.Binding)
    (rs : Option (List Recovery)) : Bool :=
  checkSealed662 files q (.staticRejected ds) && comparePredicted662 files q obs rs

theorem combined_audit_exact662 (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) (obs : List I137Observer662.Binding) (rs : Option (List Recovery)) :
    combinedAudit662 files q ds obs rs = true ↔
      DiagnosticSealed662 files q ds ∧
        ∃ e, predict662 files q = some e ∧ Predicted662 files q e ∧
          SameOwner (span662 e.original) obs rs e.spans := by
  simp only [combinedAudit662,Bool.and_eq_true,diagnostic_exact662,compare_predict_iff]

theorem prediction_unread_inert662 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    predict662 (replacePayload files path bytes) q = predict662 files q := by
  have before := (lexical_pack_exact files q p).mpr ⟨e,loaded,packed⟩
  have after := (lexical_pack_exact (replacePayload files path bytes) q p).mpr
    ⟨e,replace_unloaded_entry_written files q.path path e bytes loaded outside,packed⟩
  have located : p.call.path = q.path := by
    obtain ⟨sc,_,_,_,_,_,_,fixed⟩ := packed
    rw [fixed]
    rfl
  have skips : path ≠ p.call.path := by simpa only [located] using outside.1
  have slices : sourceSlices (replacePayload files path bytes) p.call =
      sourceSlices files p.call := by
    simp only [sourceSlices,replaced_other_path_filter _ _ _ _ skips]
  unfold predict662
  rw [before,after]
  change Option.bind (sourceSlices (replacePayload files path bytes) p.call) _ =
    Option.bind (sourceSlices files p.call) _
  rw [slices]

theorem combined_audit_unread_inert662 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu")
    (ds : List MethodFault) (obs : List I137Observer662.Binding) (rs : Option (List Recovery)) :
    combinedAudit662 (replacePayload files path bytes) q ds obs rs =
      combinedAudit662 files q ds obs rs := by
  simp only [combinedAudit662,checkSealed662,comparePredicted662,
    prediction_unread_inert662 _ _ _ _ _ _ loaded packed outside,
    unloaded_exact662 _ _ _ _ _ _ _ loaded packed roster outside]

#print axioms diagnosis_predicts_own_windows662
#print axioms combined_audit_exact662
#print axioms prediction_unread_inert662
#print axioms combined_audit_unread_inert662

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
