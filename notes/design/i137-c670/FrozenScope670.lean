import FrozenBridge670
import ScopeMask670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C669 Dots.I137.C667.Mask
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119 (ident unframe)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136 (readOccurrence occurrenceGuard runPilot651 checkPilot651)

def patchArchived (files : List OriginalFile) (file : String) (newBytes : ByteArray) : List OriginalFile :=
  files.map (fun f => if f.path = file then {f with bytes := newBytes} else f)

theorem archived_filter_ignores_other_payload (files : List OriginalFile)
    (file path : String) (elsewhere : path ≠ file) (newBytes : ByteArray) :
    (patchArchived files file newBytes).filter (fun f => f.path == path) =
    files.filter (fun f => f.path == path) := by
  induction files with
  | nil => rfl
  | cons x xs ih =>
    change ((if x.path = file then {x with bytes := newBytes} else x) ::
        patchArchived xs file newBytes).filter (fun f => f.path == path) = _
    by_cases h : x.path = file
    · simp [h,Ne.symm elsewhere,ih]
    · by_cases key : x.path = path <;> simp [h,key,ih,elsewhere]

theorem archived_path_exists_ignores_every_payload (files : List OriginalFile)
    (file path : String) (newBytes : ByteArray) :
    (patchArchived files file newBytes).any (fun f => f.path == path) =
    files.any (fun f => f.path == path) := by
  induction files with
  | nil => rfl
  | cons x xs ih =>
    change ((if x.path = file then {x with bytes := newBytes} else x) ::
        patchArchived xs file newBytes).any (fun f => f.path == path) = _
    by_cases h : x.path = file <;> simp [h,ih]

private theorem patched_unique_file (files : List OriginalFile)
    (file path : String) (elsewhere : path ≠ file) (newBytes : ByteArray) :
    capturedUnique670
      (patchArchived files file newBytes) path =
    capturedUnique670
      files path := by
  rw [capturedUnique670_eq,capturedUnique670_eq,archived_filter_ignores_other_payload _ _ _ elsewhere]

theorem actual_child_reader_skips_unloaded_payload (files : List OriginalFile) (decl : Block)
    (name edited : String) (read : readDirectMod decl = some name)
    (notLoaded : name ++ ".yu" ≠ edited) (newBytes : ByteArray) :
    readChild (patchArchived files edited newBytes) decl = readChild files decl := by
  let loader := fun (data : List OriginalFile) => do
    let n ← readDirectMod decl
    if (data.any (fun f => f.path == n ++ "/mod.yu")) then none else
      let orig ← capturedUnique670 data (n ++ ".yu")
      let blocks ← readOriginalBlocks orig
      return (⟨n,decl.origin,orig,blocks⟩ : DirectChild)
  change loader (patchArchived files edited newBytes) = loader files
  simp only [loader,read,Option.bind_eq_bind,Option.bind_some]
  rw [archived_path_exists_ignores_every_payload,patched_unique_file _ _ _ notLoaded]

/-- Dependents are determined from the original entry's directive prefix,
not from whichever child someone wants to classify as unread. -/
def directPlannedPaths (blocks : List Block) : Option (List String) :=
  let dirs := blocks.takeWhile (fun b => b.text.startsWith "mod " || b.text.startsWith "use ")
  ((dirs.filter (fun (b : Block) => b.text.startsWith "mod ")).mapM readDirectMod).map (List.map (· ++ ".yu"))

theorem archived_children_invariant (files : List OriginalFile) (mods : List Block)
    (names : List String) (read : mods.mapM readDirectMod = some names)
    (edited : String) (notLoaded : edited ∉ names.map (· ++ ".yu")) (newBytes : ByteArray) :
    mods.mapM (readChild (patchArchived files edited newBytes)) =
    mods.mapM (readChild files) := by
  induction mods generalizing names with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind] at read
    obtain ⟨name,head,r⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,tailRead,eq⟩ := Option.bind_eq_some_iff.mp r
    change some (name :: tail) = some names at eq
    have same := Option.some.inj eq
    subst names
    have h : name ++ ".yu" ≠ edited := fun eq => notLoaded (by simp [eq])
    have t : edited ∉ tail.map (· ++ ".yu") := fun e => notLoaded (by simp [e])
    simp only [List.mapM_cons,actual_child_reader_skips_unloaded_payload _ _ _ _ head h,
      ih tail tailRead t]

theorem actual_loader_ignores_unread_original_bytes (files : List OriginalFile)
    (path edited : String) (notEntry : path ≠ edited) (entry : OriginalFile) (blocks : List Block)
    (picked :
      capturedUnique670
        files path = some entry)
    (decoded : readOriginalBlocks entry = some blocks) (paths : List String)
    (plan : directPlannedPaths blocks = some paths) (notLoaded : edited ∉ paths) (newBytes : ByteArray) :
    readEntry (patchArchived files edited newBytes) path = readEntry files path := by
  unfold directPlannedPaths at plan
  obtain ⟨names,found,rfl⟩ := Option.map_eq_some_iff.mp plan
  have h := archived_children_invariant files _ names found edited notLoaded newBytes
  let loader := fun (data : List OriginalFile) => do
    let _ ← ident (← unframe path "" ".yu")
    let file ← capturedUnique670 data path
    let bs : List Block ← readOriginalBlocks file
    let directives := bs.takeWhile (fun (b : Block) => b.text.startsWith "mod " || b.text.startsWith "use ")
    let core := bs.drop directives.length
    let mods := directives.filter (fun (b : Block) => b.text.startsWith "mod ")
    let uses := directives.filter (fun (b : Block) => b.text.startsWith "use ")
    let children ← mods.mapM (readChild data)
    let nameUses ← uses.mapM readDirectUse
    if entryShapeOK path children nameUses core then
      some (⟨file,directives,children,nameUses,core⟩ : ReadEntry)
    else none
  change loader (patchArchived files edited newBytes) = loader files
  simp [loader,patched_unique_file _ _ _ notEntry,picked,decoded,h]

theorem direct_scope_preserves_old_packed_call (files : List OriginalFile)
    (q : OriginalOccurrence) (edited : String) (newBytes : ByteArray)
    (same : readEntry (patchArchived files edited newBytes) q.path = readEntry files q.path) :
    lexicalPack (patchArchived files edited newBytes) q = lexicalPack files q := by
  simp [lexicalPack,same]

theorem archived_name_window_unchanged_off_file (files : List OriginalFile)
    (token : NameWindow) (edited : String) (off : token.site.path ≠ edited) (newBytes : ByteArray) :
    checksName (patchArchived files edited newBytes) token = checksName files token := by
  unfold checksName
  rw [archived_filter_ignores_other_payload _ _ _ off]

theorem static_diagnostics_ignore_change_outside_pack_and_cited_files
    (files : List OriginalFile) (q : OriginalOccurrence) (edited : String) (newBytes : ByteArray)
    (samePack : lexicalPack (patchArchived files edited newBytes) q = lexicalPack files q)
    (p : PackedEntry) (packed : lexicalPack files q = some p)
    (s : LoadedMethods) (scan : readLoadedMethods p = some s)
    (off : ∀ t ∈ s.tokens, t.site.path ≠ edited) :
    readMethodFaults (patchArchived files edited newBytes) q = readMethodFaults files q := by
  have e : s.tokens.all (checksName (patchArchived files edited newBytes)) =
      s.tokens.all (checksName files) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro a t h
    · simpa only [archived_name_window_unchanged_off_file _ _ _ (off _ h)] using a t h
    · simpa only [archived_name_window_unchanged_off_file _ _ _ (off _ h)] using a t h
  unfold readMethodFaults
  rw [samePack,packed]
  simp only [Option.bind_eq_bind,Option.bind_some,scan,e]

theorem archive_occurrence_eq_off_edited_path (files : List OriginalFile)
    (site : FileSite) (edited : String) (off : site.path ≠ edited) (newBytes : ByteArray) :
    readOccurrence (patchArchived files edited newBytes) site = readOccurrence files site := by
  unfold readOccurrence
  rw [archived_filter_ignores_other_payload _ _ _ off]

theorem real_packed_static_scope_controls_all_tokens
    (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry) (s : LoadedMethods)
    (packed : lexicalPack files q = some p)
    (scan : readLoadedMethods p = some s) (edited : String) (newBytes : ByteArray)
    (same : readEntry (patchArchived files edited newBytes) q.path = readEntry files q.path)
    (elsewhere : ∀ b ∈ p.staticBlocks, b.original.origin.path ≠ edited) :
    readMethodFaults (patchArchived files edited newBytes) q = readMethodFaults files q := by
  apply static_diagnostics_ignore_change_outside_pack_and_cited_files
    files q edited newBytes (direct_scope_preserves_old_packed_call _ _ _ _ same) p packed s scan
  intro t h
  obtain ⟨b,hb,site⟩ := loaded_token_origin650 p s ((read_loaded_methods_exact _ _).mp scan) t h
  exact site ▸ elsewhere b hb

theorem old_guard_unchanged_if_packed_site_is_on_another_path
    (files : List OriginalFile) (q : OriginalOccurrence) (edited : String)
    (newBytes : ByteArray) (p : PackedEntry)
    (packed : lexicalPack files q = some p) (off : p.call.path ≠ edited)
    (same : lexicalPack (patchArchived files edited newBytes) q = lexicalPack files q) :
    occurrenceGuard (patchArchived files edited newBytes) q = occurrenceGuard files q := by
  simp [occurrenceGuard,same,packed,archive_occurrence_eq_off_edited_path _ _ _ off]

theorem replayed_archived_static_endpoints_unchanged_if_fault_and_guard_unchanged
    (files : List OriginalFile) (q : OriginalOccurrence) (edited : String)
    (newBytes : ByteArray) (fs : List MethodFault)
    (faults : readMethodFaults (patchArchived files edited newBytes) q = readMethodFaults files q)
    (guard : occurrenceGuard (patchArchived files edited newBytes) q = occurrenceGuard files q) :
    (runPilot651 (patchArchived files edited newBytes) q = some (.staticRejected fs) ↔
      runPilot651 files q = some (.staticRejected fs)) ∧
    checkPilot651 (patchArchived files edited newBytes) q (.staticRejected fs) =
      checkPilot651 files q (.staticRejected fs) := by
  have run : runPilot651 (patchArchived files edited newBytes) q = some (.staticRejected fs) ↔
      runPilot651 files q = some (.staticRejected fs) := by
    unfold runPilot651 runPilot650
    rw [faults,guard]
    cases h : readMethodFaults files q with
    | none => simp
    | some ds =>
      cases ds with
      | nil => simp [Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.runPilot648]
      | cons d ds => rfl
  exact ⟨run,by simp [checkPilot651,run]⟩

#print axioms archived_filter_ignores_other_payload
#print axioms archived_path_exists_ignores_every_payload
#print axioms actual_child_reader_skips_unloaded_payload
#print axioms archived_children_invariant
#print axioms actual_loader_ignores_unread_original_bytes
#print axioms direct_scope_preserves_old_packed_call
#print axioms archived_name_window_unchanged_off_file
#print axioms static_diagnostics_ignore_change_outside_pack_and_cited_files
#print axioms archive_occurrence_eq_off_edited_path
#print axioms real_packed_static_scope_controls_all_tokens
#print axioms old_guard_unchanged_if_packed_site_is_on_another_path
#print axioms replayed_archived_static_endpoints_unchanged_if_fault_and_guard_unchanged
end Dots.I137.C670
