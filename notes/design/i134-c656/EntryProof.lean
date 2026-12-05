import RawBlocks
import LoaderAgreement

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

set_option maxRecDepth 38000
set_option cbv.maxSteps 15000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

namespace C656ChunkEntry
open C656Fixture C656RawBlocks C656LoaderAgreement

theorem block_tape : checkOffsetTape656 blocks 0 0 = true := by cbv

theorem lexer_matches : pinnedLocate fixture (blocks.map (·.text)) 0 0 = blocks := by
  rw [layout_agrees]
  exact checked_offset_tape_layout656 fixture blocks 0 0 block_tape fixture_windows

theorem exact_blocks_written : BlocksWritten fixture blocks := by
  have utf : String.fromUTF8? fixture.bytes = some contents := by
    change String.fromUTF8? contents.toByteArray = some contents
    exact Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.string_from_its_own_bytes contents
  have frame : unframe contents "" "\n" = some body := by
    rw [fixture_spelling]
    exact trailing_lf_frames622 body
  have split : splitAll body "\n\n" = blocks.map (·.text) :=
    split_all_good_blocks622 _ (by decide) fixture_clean
  refine ⟨contents,body,utf,frame,?_⟩
  dsimp only
  rw [split]
  refine ⟨?_,rfl,rfl,lexer_matches.symm,fixture_windows⟩
  apply List.any_eq_false.mpr
  intro t listed emptyFlag
  have empty : t = "" := String.isEmpty_iff.mp emptyFlag
  have len := positive_blocks t listed
  rw [empty,String.utf8ByteSize_empty] at len
  omega

theorem exact_entry_written : EntryReadWritten files q.path entry := by
  have directives : entry.directives = blocks.takeWhile (fun b =>
      b.text.startsWith "mod " || b.text.startsWith "use ") := by
    simp only [entry,blocks,List.takeWhile_cons]
    have mr : "enum e = t".startsWith "mod " = false := by rw [starts622]; decide
    have ur : "enum e = t".startsWith "use " = false := by rw [starts622]; decide
    simp [mr,ur]
  refine ⟨⟨"a","a",rfl,rfl⟩,rfl,⟨blocks,exact_blocks_written,directives,rfl⟩,True.intro,True.intro,?_⟩
  refine ⟨List.nodup_nil,by simp [entry],by simp [entry],by simp [entry],?_⟩
  change blocks ≠ []
  simp [blocks]

theorem exact_entry : readEntry files q.path = some entry :=
  (direct_entry_exact _ _ _).mpr exact_entry_written


#print axioms exact_entry
end C656ChunkEntry
