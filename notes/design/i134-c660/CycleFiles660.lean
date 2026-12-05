import OrdinaryLoader
import OrdinaryArgument

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C656FramedFiles C656OrdinaryData C656OrdinaryArgument

namespace C660
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

def cyclicText : String := include_str "fixtures/ordinary-k2-child.yu"
def cyclicBlockText := "our impl V ({n: 'a}) (A 'r):\n    where L('a, a = e)\n    our x.v y = \"\""
def cyclicBlock : Block := ⟨cyclicBlockText,⟨"h.yu",0,0,cyclicBlockText.utf8ByteSize⟩⟩
def cyclicFile : OriginalFile := ⟨"h.yu",cyclicText.toUTF8⟩
def files : List OriginalFile := [entryFile,cyclicFile]
def cyclicChild : DirectChild := ⟨"h",⟨"e.yu",0,0,6⟩,cyclicFile,[cyclicBlock]⟩
def cycleRoot : ReadEntry :=
  ⟨entryFile,entryBlocks.take 1,[cyclicChild],[],entryBlocks.drop 1⟩

private def cleanScan : List Char → Bool
  | [] => true
  | [x] => x != '\n'
  | x :: y :: ys => (x != '\n' || y != '\n') && cleanScan (y :: ys)

private theorem clean_scan_exact (xs : List Char) : cleanScan xs = true ↔ CleanBlock622 xs := by
  induction xs with
  | nil => simp [cleanScan,CleanBlock622]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cleanScan,CleanBlock622]
    | cons y ys => simp [cleanScan,CleanBlock622,ih]

theorem child_frame : BlocksWritten cyclicFile [cyclicBlock] := by
  apply framed_blocks "h.yu" cyclicText cyclicBlockText [cyclicBlock] (by cbv) rfl (by decide)
  · intro b h
    change b ∈ [cyclicBlockText] at h
    cases List.mem_singleton.mp h
    apply (clean_scan_exact _).mp
    cbv
  · cbv
  · intro b h
    cases List.mem_singleton.mp h
    exact ⟨rfl,by decide,by decide,by cbv⟩

theorem entry_written : EntryReadWritten files q.path cycleRoot := by
  obtain ⟨path,_,framed,_,uses,_⟩ := C656OrdinaryLoader.exact_root_written
  refine ⟨path,rfl,framed,?_,uses,?_⟩
  · change Corresponds (ChildWritten files)
      ([entryBlocks[0]'(by decide)].filter (fun b => b.text.startsWith "mod ")) [cyclicChild]
    have yes : (entryBlocks[0]'(by decide)).text.startsWith "mod " = true := by
      change "mod h;".startsWith "mod " = true
      rw [starts622]; decide
    have m : ModWritten (entryBlocks[0]'(by decide)) "h" := by
      apply (direct_mod_exact _ _).mp
      change readDirectMod ⟨"mod h;",⟨"e.yu",0,0,6⟩⟩ = some "h"
      cbv
    simp only [List.filter_cons,List.filter_nil,yes,ite_true]
    exact ⟨⟨m,rfl,rfl,rfl,child_frame⟩,True.intro⟩
  · refine ⟨by simp [cycleRoot],?_,?_,?_,?_⟩
    · intro c mem
      change c ∈ [cyclicChild] at mem
      cases List.mem_singleton.mp mem
      change "h.yu" ≠ "e.yu"
      decide
    · intro c mem b one
      change c ∈ [cyclicChild] at mem
      cases List.mem_singleton.mp mem
      change b ∈ [cyclicBlock] at one
      cases List.mem_singleton.mp one
      change cyclicBlockText.startsWith "mod " = false
      rw [starts622]; decide
    · intro c impossible; exact (List.not_mem_nil impossible).elim
    · change entryBlocks.drop 1 ≠ []; nofun

theorem entry_read : readEntry files q.path = some cycleRoot :=
  (direct_entry_exact _ _ _).mpr entry_written

theorem call_written : CallWritten cycleRoot q callBlock := call_located

theorem argument_read : readArgument cycleRoot q = some actualArgument :=
  (argument_exact _ _ _).mpr argument_authored

#print axioms child_frame
#print axioms entry_written
#print axioms argument_read
end C660
