import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedFilePieces631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

theorem readerUTF : String.fromUTF8? file.emit.toUTF8 = some file.emit :=
  S1.string_from_its_own_bytes _

theorem readerFrame : unframe file.emit "" "\n" = some (String.intercalate "\n\n" blocks) := by
  change unframe (String.intercalate "\n\n" blocks ++ "\n") "" "\n" = _
  exact trailing_lf_frames622 _

private theorem blockNonempty : blocks ≠ [] := by
  intro hh
  change rows ++ [file.recursion.emit,calls] = [] at hh
  have hnil := (List.append_eq_nil_iff.mp hh).2
  contradiction

theorem readerSeparation : splitAll (String.intercalate "\n\n" blocks) "\n\n" = blocks :=
  split_all_good_blocks622 _ blockNonempty (fun _ => blockClean)

theorem readerReverse : blocks.reverse = calls :: file.recursion.emit :: rows.reverse := by
  simp only [blocks,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append]

theorem readerCallLines : splitAll calls "\n" = [file.producer.emit,file.consumer.emit] := by
  have h := split_lf_lines623 [file.producer.emit,file.consumer.emit] (by simp) callsClean
  rw [String.intercalate_cons_cons,String.intercalate_singleton] at h
  simpa only [calls,String.append_assoc] using h

theorem readerP : parseCall file.producer.emit = some (.call file.producer) :=
  call_emit_roundtrip623 _ (by decide)

theorem readerFail : rows.mapM (parseRow2 ["Visit"]) = none :=
  mapM_none_of_member (parseRow2 ["Visit"]) bad_in_rows nested_row_is_lost

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
