import NominalBareGap658

open C658Bare
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658Bare

private theorem coreWindow {files : List OriginalFile} {path : String}
    {e : ReadEntry} (entry : EntryReadWritten files path e) {b : Block} (core : b ∈ e.core) :
    WindowInOriginal files b.text.toUTF8 b.origin := by
  obtain ⟨_,uniq,⟨bs,blocks,_,rest⟩,_,_,_⟩ := entry
  have raw : b ∈ bs := List.mem_of_mem_drop (rest ▸ core)
  obtain ⟨_,_,_,_,_,_,_,_,windows⟩ := blocks
  obtain ⟨name,lo,hi,read⟩ := windows b raw
  have got : e.file ∈ files.filter (fun f => f.path == path) := by simp [uniq]
  have ep := beq_iff_eq.mp (List.mem_filter.mp got).2
  exact ⟨e.file,by rw [name,ep]; exact uniq,lo,hi,read⟩

/-- A bare-owner certificate carries checked windows for the declaration
and enum, tied to the entry that authored the terminal, not copied
from another file with the same declaration spelling. -/
theorem bare_gap_has_original_windows658 {files : List OriginalFile}
    {q : OriginalOccurrence} {b : BareNominal} (h : BareGapWritten files q b) :
    WindowInOriginal files b.owner.text.toUTF8 b.owner.origin ∧
    WindowInOriginal files b.enumeration.text.toUTF8 b.enumeration.origin := by
  obtain ⟨f,st,n,front,_,_,_,_,ow,_,_,_,en,_⟩ := h
  have owner : b.owner ∈ writtenOwnerBlocks655 f.entry n.owner := by rw [ow]; simp
  have enumBlock : b.enumeration ∈ writtenEnumBlocks655 f.entry n.inputEnum := by rw [en]; simp
  have ownerCore : b.owner ∈ f.entry.core :=
    (List.dropLast_sublist _).subset ((List.mem_filter.mp owner).1)
  have enumCore : b.enumeration ∈ f.entry.core :=
    (List.dropLast_sublist _).subset ((List.mem_filter.mp enumBlock).1)
  exact ⟨coreWindow front.1 ownerCore,coreWindow front.1 enumCore⟩

#print axioms bare_gap_has_original_windows658
end C658Bare
