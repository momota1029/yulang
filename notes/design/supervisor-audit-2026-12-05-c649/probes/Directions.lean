import Audit.I131C649LiteralApply

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

set_option maxRecDepth 8000
set_option maxHeartbeats 180000

private def paddingFile (path text : String) : OriginalFile := ⟨path, text.toUTF8⟩

private def paddingFiles : List OriginalFile := [
  paddingFile "audit-empty.yu" "",
  paddingFile "audit-leading.yu" "\nmy padding = 1\n",
  paddingFile "audit-trailing.yu" "my padding = 1\n\n",
  paddingFile "audit-consecutive.yu" "my padding = 1\n\n\nmy more = 2\n"
]

private def extendedBundle : List OriginalFile := nestedFiles648 ++ paddingFiles

private theorem appendChildren {files extra : List OriginalFile} {xs : List Block} {ys : List DirectChild}
    (written : Corresponds (ChildWritten files) xs ys)
    (absent : ∀ c ∈ ys, extra.any (fun f => f.path == c.name ++ "/mod.yu") = false ∧
      extra.filter (fun f => f.path == c.name ++ ".yu") = []) :
    Corresponds (ChildWritten (files ++ extra)) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact written
  | cons x tail ih =>
    cases ys with
    | nil => exact written
    | cons y rest =>
      obtain ⟨decl, loc, alt, target, blocks⟩ := written.1
      have ⟨noAlt, noMatch⟩ := absent y (List.mem_cons_self)
      refine ⟨⟨decl, loc, ?_, ?_, blocks⟩, ih written.2 fun c hc => absent c (List.mem_cons_of_mem _ hc)⟩
      · rw [List.any_append, alt, noAlt]
        rfl
      · rw [List.filter_append, target, noMatch, List.append_nil]

/-- The additional files have paths outside the old entry and direct edges. -/
private theorem appendEntry {files extra : List OriginalFile} {path : String} {e : ReadEntry}
    (written : EntryReadWritten files path e)
    (root : extra.filter (fun f => f.path == path) = [])
    (children : ∀ c ∈ e.children, extra.any (fun f => f.path == c.name ++ "/mod.yu") = false ∧
      extra.filter (fun f => f.path == c.name ++ ".yu") = []) :
    EntryReadWritten (files ++ extra) path e := by
  obtain ⟨pathOK, one, blocks, loads, uses, shape⟩ := written
  refine ⟨pathOK, ?_, blocks, appendChildren loads children, uses, shape⟩
  rw [List.filter_append, one, root, List.append_nil]

private theorem extendedEntryRead :
    EntryReadWritten extendedBundle authoredSite648.path nestedActual649 := by
  have old : EntryReadWritten nestedFiles648 authoredSite648.path nestedActual649 :=
    (direct_entry_exact _ _ _).mp nested_loaded649
  apply appendEntry old
  · rfl
  · intro c member
    change c ∈ [nestedChild1, nestedChild2] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem extendedProjection :
    EntryProjectionWritten extendedBundle authoredSite648 nestedPacked649 := by
  obtain ⟨_, _, _, static⟩ := nested_projection_complete649
  exact ⟨nestedActual649, extendedEntryRead, (pack_entry_exact _ _ _).mp nested_packed_result649, static⟩

private theorem extendedSource :
    SourceWritten645 nestedPacked649.emit.toUTF8 nestedPacked649.blocks.length nestedSource648 := by
  have bytes : nestedPacked649.emit.toUTF8 = Nested631.file.emit.toUTF8 := by
    simp only [PackedEntry.emit, Source2.emit, nested_packed_text649]
  have row : nestedPacked649.blocks.length = Nested631.file.consumerRow := by
    simpa [Source2.consumerRow, Source2.recRow] using congrArg List.length nested_packed_text649
  rw [bytes, row]
  exact nested_old_written648

/-- Derive a checked answer from written premises on the extended bundle,
then take the same answer through reverse. -/
theorem extended_both_directions :
    ∃ r w out, AnswerWritten646 nestedPacked649.emit.toUTF8 nestedPacked649.blocks.length nestedSource648 r w ∧
      TracedAnswerWritten extendedBundle nestedPacked649 r w out ∧
      checkPilot648 extendedBundle authoredSite648 out = true ∧
      ∃ p src r' w', EntryProjectionWritten extendedBundle authoredSite648 p ∧
        SourceWritten645 p.emit.toUTF8 p.blocks.length src ∧
        AnswerWritten646 p.emit.toUTF8 p.blocks.length src r' w' ∧
        TracedAnswerWritten extendedBundle p r' w' out := by
  let both := scoped_known_direct_visibility_holds649 extendedBundle authoredSite648
  obtain ⟨r, w, out, written, trace, accepted⟩ :=
    both.1 nestedPacked649 nestedSource648 extendedProjection extendedSource
  exact ⟨r, w, out, written, trace, accepted, both.2 out accepted⟩

/-- Reverse also rules out every submitted output at the producer ordinal
of the same original file, on the independently extended bundle. -/
theorem wrong_occurrence_is_false (out : Pilot648) :
    checkPilot648 extendedBundle ⟨"entry.yu", 15⟩ out = false := by
  cases good : checkPilot648 extendedBundle ⟨"entry.yu", 15⟩ out
  · rfl
  · obtain ⟨p, _, _, _, projection, _⟩ :=
      (scoped_known_direct_visibility_holds649 extendedBundle ⟨"entry.yu", 15⟩).2 out good
    have wrong : 15 = 16 := same_entry_row_unique649
      (a := ⟨"entry.yu", 15⟩) (b := authoredSite648) rfl projection extendedProjection
    exact False.elim ((by decide : ¬ (15 : Nat) = 16) wrong)

/-- When the named entry is empty, the reader has no written projection or
checker result. These implications exercise both halves on the same bytes. -/
theorem empty_entry_boundary :
    (∀ out, checkPilot648 [paddingFile "void.yu" ""] ⟨"void.yu", 0⟩ out = false) ∧
    (∀ p src, EntryProjectionWritten [paddingFile "void.yu" ""] ⟨"void.yu", 0⟩ p →
      ¬ SourceWritten645 p.emit.toUTF8 p.blocks.length src) := by
  let files := [paddingFile "void.yu" ""]
  let call : OriginalOccurrence := ⟨"void.yu", 0⟩
  change (∀ out, checkPilot648 files call out = false) ∧ _
  have absent : runPilot648 files call = none := by decide +kernel
  have rejected (out : Pilot648) : checkPilot648 files call out = false := by
    simp [checkPilot648, absent]
  refine ⟨rejected, ?_⟩
  intro p src projection source
  obtain ⟨_, _, out, _, _, accepted⟩ :=
    (scoped_known_direct_visibility_holds649 files call).1 p src projection source
  rw [rejected out] at accepted
  exact Bool.noConfusion accepted

private def canonicalBlocks : List String := ["樹", "分岐\n葉"]

/-- Probe the separator lemma itself, including invalid candidate partitions.
The putative equal bytes and block count are enough to reject extra LFs. -/
theorem separator_boundary (blocks : List String) (count : blocks.length = 2)
    (bytes : (String.intercalate "\n\n" blocks ++ "\n").toUTF8 =
      (String.intercalate "\n\n" canonicalBlocks ++ "\n").toUTF8) :
    blocks = canonicalBlocks := by
  apply partition_by_separator_budget649 blocks canonicalBlocks
  · rintro rfl
    contradiction
  · decide
  · exact count
  · intro s h
    simp [canonicalBlocks] at h
    rcases h with rfl | rfl <;> decide
  · exact bytes

example : blockPenalty649 "".toList = 1 := by decide
example : blockPenalty649 "\n樹".toList = 1 := by decide
example : blockPenalty649 "樹\n".toList = 1 := by decide
example : blockPenalty649 "樹\n\n葉".toList = 1 := by decide

#print axioms extended_both_directions
#print axioms wrong_occurrence_is_false
#print axioms empty_entry_boundary
#print axioms separator_boundary
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
