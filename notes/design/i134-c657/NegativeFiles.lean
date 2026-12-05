import OrdinaryLoader
import OrdinaryArgument

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C656FramedFiles C656OrdinaryData C656OrdinaryArgument

namespace C657
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

inductive Side where
  | hidden | ourPub | pubOur
  deriving DecidableEq, Repr

def childSource : Side → String
  | .hidden => include_str "fixtures/hidden.yu"
  | .ourPub => include_str "fixtures/our-pub.yu"
  | .pubOur => include_str "fixtures/pub-our.yu"

def hidBlock : Block :=
  ⟨"my impl V ({n: 'a}) (A 'r):\n    our x.v y = \"\"",⟨"h.yu",0,0,46⟩⟩
def ourAt (row offset : Nat) : Block :=
  ⟨"our impl V ({n: 'a}) (A 'r):\n    our x.v y = \"\"",⟨"h.yu",row,offset,offset+47⟩⟩
def pubAt (row offset : Nat) : Block :=
  ⟨"pub impl V ({n: 'a}) (A 'r):\n    our x.v y = \"\"",⟨"h.yu",row,offset,offset+47⟩⟩
def blocks : Side → List Block
  | .hidden => [hidBlock]
  | .ourPub => [ourAt 0 0,pubAt 1 49]
  | .pubOur => [pubAt 0 0,ourAt 1 49]

def file (s : Side) : OriginalFile := ⟨"h.yu",(childSource s).toUTF8⟩
def files (s : Side) : List OriginalFile := [entryFile,file s]
def variantChild (s : Side) : DirectChild := ⟨"h",⟨"e.yu",0,0,6⟩,file s,blocks s⟩
def variantRoot (s : Side) : ReadEntry :=
  ⟨entryFile,entryBlocks.take 1,[variantChild s],[],entryBlocks.drop 1⟩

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

theorem on_child_blocks {P : Block → Prop}
    (hidden : P hidBlock) (a : P (ourAt 0 0)) (b : P (pubAt 1 49))
    (c : P (pubAt 0 0)) (d : P (ourAt 1 49)) :
    ∀ s b', b' ∈ blocks s → P b' := by
  intro s x mem
  cases s <;> simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
  · subst x; exact hidden
  · rcases mem with rfl | rfl
    · exact a
    · exact b
  · rcases mem with rfl | rfl
    · exact c
    · exact d

theorem child_clean (s : Side) : ∀ b ∈ (blocks s).map (·.text), CleanBlock622 b.toList := by
  intro word h
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
  apply on_child_blocks (P := fun b => CleanBlock622 b.text.toList) _ _ _ _ _ s b m
  all_goals apply (clean_scan_exact _).mp; cbv

theorem child_windows (s : Side) : ∀ b ∈ blocks s, IsOriginalBlock (file s) b := by
  intro x mem
  cases s <;> simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
  · subst x; exact ⟨rfl,by decide,by decide,by cbv⟩
  · rcases mem with rfl | rfl <;> exact ⟨rfl,by decide,by decide,by cbv⟩
  · rcases mem with rfl | rfl <;> exact ⟨rfl,by decide,by decide,by cbv⟩

theorem child_frame (s : Side) : BlocksWritten (file s) (blocks s) := by
  exact framed_blocks "h.yu" (childSource s)
    ("\n\n".intercalate ((blocks s).map (·.text))) (blocks s)
    (by cases s <;> rfl) rfl (by cases s <;> decide) (child_clean s)
    (by cases s <;> cbv) (child_windows s)

theorem variant_entry (s : Side) : EntryReadWritten (files s) q.path (variantRoot s) := by
  obtain ⟨path,_,framed,_,uses,_⟩ := C656OrdinaryLoader.exact_root_written
  refine ⟨path,rfl,framed,?_,uses,?_⟩
  · change Corresponds (ChildWritten (files s))
      ([entryBlocks[0]'(by decide)].filter (fun b => b.text.startsWith "mod ")) [variantChild s]
    have yes : (entryBlocks[0]'(by decide)).text.startsWith "mod " = true := by
      change "mod h;".startsWith "mod " = true
      rw [starts622]; decide
    have m : ModWritten (entryBlocks[0]'(by decide)) "h" := by
      apply (direct_mod_exact _ _).mp
      change readDirectMod ⟨"mod h;",⟨"e.yu",0,0,6⟩⟩ = some "h"
      cbv
    simp only [List.filter_cons,List.filter_nil,yes,ite_true]
    exact ⟨⟨m,rfl,rfl,rfl,child_frame s⟩,True.intro⟩
  · refine ⟨by simp [variantRoot],?_,?_,?_,?_⟩
    · intro c mem
      change c ∈ [variantChild s] at mem
      cases List.mem_singleton.mp mem
      change "h.yu" ≠ "e.yu"
      decide
    · intro c mem b one
      change c ∈ [variantChild s] at mem
      cases List.mem_singleton.mp mem
      change b ∈ blocks s at one
      apply on_child_blocks (P := fun x => x.text.startsWith "mod " = false) _ _ _ _ _ s b one
      all_goals rw [starts622]; decide
    · intro c impossible; exact (List.not_mem_nil impossible).elim
    · change entryBlocks.drop 1 ≠ []; nofun

theorem variant_read (s : Side) : readEntry (files s) q.path = some (variantRoot s) :=
  (direct_entry_exact _ _ _).mpr (variant_entry s)

theorem variant_call (s : Side) : CallWritten (variantRoot s) q callBlock :=
  call_located

theorem variant_argument (s : Side) : readArgument (variantRoot s) q = some actualArgument :=
  (argument_exact _ _ _).mpr argument_authored

#print axioms child_frame
#print axioms variant_entry
#print axioms variant_argument
end C657
