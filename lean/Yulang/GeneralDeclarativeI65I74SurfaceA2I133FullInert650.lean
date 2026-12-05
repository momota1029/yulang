import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Goal650
import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Unloaded650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open I125Upper643

private theorem same_option_of_values {α : Type} (a b : Option α)
    (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some x => have bad := (h x).mpr rfl; contradiction

private theorem subset_static {e : ReadEntry} {q : OriginalOccurrence} {p : PackedEntry}
    (h : PackedWritten e q p) (b : PackedBlock) (hb : b ∈ p.blocks) : b ∈ p.staticBlocks := by
  obtain ⟨s,_,_,visible,static_,_,_,_⟩ := h
  rw [visible] at hb
  rw [static_]
  simp only [List.mem_append, List.mem_map] at hb ⊢
  rcases hb with (outer | ⟨i,hi,rfl⟩) | tail
  · exact Or.inl (Or.inl outer)
  · exact Or.inl (Or.inr ⟨i,(List.mem_filter.mp hi).1,rfl⟩)
  · exact Or.inr tail

private theorem same_original_window (files : List OriginalFile) (path : String) (bytes : ByteArray)
    (content : ByteArray) (s : FileSite) (outside : path ≠ s.path) :
    WindowInOriginal (replacePayload files path bytes) content s ↔
      WindowInOriginal files content s := by
  unfold WindowInOriginal
  rw [replaced_other_path_filter _ _ _ _ outside]

private theorem same_block_window (files : List OriginalFile) (path : String) (bytes : ByteArray)
    (text : String) (span : Site) (b : PackedBlock) (origin : Nat) (s : FileSite)
    (outside : path ≠ b.original.origin.path) :
    BlockWindowWritten (replacePayload files path bytes) text span b origin s ↔
      BlockWindowWritten files text span b origin s := by
  let original : FileSite := ⟨b.original.origin.path,b.original.origin.row,
    b.original.origin.lo+b.dropBytes+(span.lo-origin),
    b.original.origin.lo+b.dropBytes+(span.hi-origin)⟩
  have pairing := same_original_window files path bytes
    (text.toUTF8.extract span.lo span.hi) original outside
  unfold BlockWindowWritten
  constructor <;> rintro ⟨lo,ne,hi,rfl,bounds,window⟩
  · exact ⟨lo,ne,hi,rfl,bounds,pairing.mp window⟩
  · exact ⟨lo,ne,hi,rfl,bounds,pairing.mpr window⟩

private theorem same_packed_window (files : List OriginalFile) (path : String) (bytes : ByteArray)
    (text : String) (span : Site) (bs : List PackedBlock) (origin : Nat) (s : FileSite)
    (outside : ∀ b ∈ bs, path ≠ b.original.origin.path) :
    PackedWindowWritten (replacePayload files path bytes) text span bs origin s ↔
      PackedWindowWritten files text span bs origin s := by
  induction bs generalizing origin with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    unfold PackedWindowWritten
    rw [same_block_window files path bytes text span b origin s (outside b (by simp)),
      ih _ (fun x hx => outside x (List.mem_cons_of_mem _ hx))]

private theorem same_site_written (files : List OriginalFile) (path : String) (bytes : ByteArray)
    (p : PackedEntry) (span : Site) (s : FileSite)
    (outside : ∀ b ∈ p.blocks, path ≠ b.original.origin.path) :
    OriginalSiteWritten (replacePayload files path bytes) p span s ↔
      OriginalSiteWritten files p span s := by
  simp only [OriginalSiteWritten, same_packed_window files path bytes p.emit span p.blocks 0 _ outside]

private theorem same_trace_function (files : List OriginalFile) (path : String) (bytes : ByteArray)
    (p : PackedEntry) (r : MethodReport645) (w : MethodWire646)
    (outside : ∀ b ∈ p.blocks, path ≠ b.original.origin.path) :
    traceOutput (replacePayload files path bytes) p r w = traceOutput files p r w := by
  apply same_option_of_values
  intro answer
  rw [traced_answer_exact, traced_answer_exact]
  have same : OriginalSiteWritten (replacePayload files path bytes) p =
      OriginalSiteWritten files p := by
    funext span s
    exact propext (same_site_written files path bytes p span s outside)
  have seat : CarrierSeatWritten (replacePayload files path bytes) p = CarrierSeatWritten files p := by
    funext s trace
    simp only [CarrierSeatWritten,same]
  cases r <;> cases w <;> cases answer <;>
    simp only [TracedAnswerWritten,RoleTraceWritten,LeafTraceWritten,
      UpperTraceWritten,CollisionTraceWritten,same,seat]

/-- On the authored direct-load scope, even changing unread bytes to invalid
UTF-8 cannot alter the full pilot result: static diagnostics, accepted
report, physical wire, and file-qualified trace all remain exactly equal.
The bundle's path roster, including the module-layout alternatives used
by the loader, is held fixed. -/
theorem replace_unloaded_full_pilot_equal650 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods) (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    runPilot650 (replacePayload files path bytes) q = runPilot650 files q := by
  have staticSame := replace_unloaded_static_equal650 files q e p s path bytes loaded packed roster outside
  have paths (b : PackedBlock) (hb : b ∈ p.blocks) : path ≠ b.original.origin.path := by
    rcases static_block_paths loaded packed b (subset_static packed b hb) with he | ⟨c,hc,he⟩
    · rw [he]; exact outside.1
    · rw [he]; exact outside.2 c hc
  have sameReader :
      prepareEntry648 (replacePayload files path bytes) q = prepareEntry648 files q := by
    have e1 := (direct_entry_exact files q.path e).mpr loaded
    have e2 := (direct_entry_exact (replacePayload files path bytes) q.path e).mpr
      (replace_unloaded_entry_written files q.path path e bytes loaded outside)
    simp only [prepareEntry648,Option.bind_eq_bind,e1,e2,Option.bind_some]
  have sameOld : runPilot648 (replacePayload files path bytes) q = runPilot648 files q := by
    unfold runPilot648
    rw [sameReader]
    cases prep : prepareEntry648 files q with
    | none => rfl
    | some actual =>
      obtain ⟨entry,rd,pk,_⟩ := (prepare_entry_exact files q actual).mp prep
      have eEq : entry = e := Option.some.inj (((direct_entry_exact files q.path entry).mpr rd).symm.trans
        ((direct_entry_exact files q.path e).mpr loaded))
      subst entry
      have pEq : actual = p := Option.some.inj (((pack_entry_exact e q actual).mpr pk).symm.trans
        ((pack_entry_exact e q p).mpr packed))
      subst actual
      cases ran : runKnown646 p.emit.toUTF8 p.blocks.length with
      | none => simp only [Option.bind_eq_bind,Option.bind_some,ran,Option.bind_none]
      | some anw =>
        obtain ⟨r,w⟩ := anw
        simp only [Option.bind_eq_bind,Option.bind_some,ran,same_trace_function files path bytes p r w paths]
  simp only [runPilot650,staticSame,sameOld]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
