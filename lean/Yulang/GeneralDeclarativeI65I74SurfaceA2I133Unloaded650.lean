import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Static650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

/-- Replace payloads at a fixed path; this operation never adds or moves
a path, so the direct loader's alternative-path guard is unchanged. -/
def replacePayload (files : List OriginalFile) (path : String) (bytes : ByteArray) :
    List OriginalFile :=
  files.map fun f => if f.path = path then {f with bytes := bytes} else f

theorem replaced_other_path_filter (files : List OriginalFile) (path probe : String)
    (bytes : ByteArray) (hne : path ≠ probe) :
    (replacePayload files path bytes).filter (fun f => f.path == probe) =
      files.filter (fun f => f.path == probe) := by
  induction files with
  | nil => rfl
  | cons f fs ih =>
    change ((if f.path = path then {f with bytes := bytes} else f) ::
      replacePayload fs path bytes).filter _ = (f :: fs).filter _
    by_cases h : f.path = path
    · simp [h,hne,ih]
    · simp [List.filter_cons,h,ih]

theorem replaced_paths_exist (files : List OriginalFile) (path probe : String)
    (bytes : ByteArray) :
    (replacePayload files path bytes).any (fun f => f.path == probe) =
      files.any (fun f => f.path == probe) := by
  induction files with
  | nil => rfl
  | cons f fs ih =>
    change ((if f.path = path then {f with bytes := bytes} else f) ::
      replacePayload fs path bytes).any _ = (f :: fs).any _
    by_cases h : f.path = path <;> simp [h,ih]

private theorem replaced_children_written (files : List OriginalFile) (path : String)
    (bytes : ByteArray) (bs : List Block) (cs : List DirectChild)
    (h : Corresponds (ChildWritten files) bs cs)
    (away : ∀ c ∈ cs, path ≠ c.name ++ ".yu") :
    Corresponds (ChildWritten (replacePayload files path bytes)) bs cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp [Corresponds] at *
  | cons b bs ih =>
    cases cs with
    | nil => exact h
    | cons c cs =>
      obtain ⟨⟨mod,ord,alt,pick,blocks⟩,rest⟩ := h
      exact ⟨⟨mod,ord,by rw [replaced_paths_exist]; exact alt,
        by rw [replaced_other_path_filter _ _ _ _ (away c (by simp))]; exact pick,blocks⟩,
        ih cs rest (fun j hj => away j (List.mem_cons_of_mem _ hj))⟩

theorem replace_unloaded_entry_written (files : List OriginalFile) (entry path : String)
    (e : ReadEntry) (bytes : ByteArray) (h : EntryReadWritten files entry e)
    (outside : path ≠ entry ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    EntryReadWritten (replacePayload files path bytes) entry e := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨h1,by rw [replaced_other_path_filter _ _ _ _ outside.1]; exact h2,h3,
    replaced_children_written _ _ _ _ _ h4 outside.2, h5,h6⟩

private theorem selected_path {files : List OriginalFile} {file : OriginalFile} {path : String}
    (h : files.filter (fun f => f.path == path) = [file]) :
    file.path = path := by
  have hm : file ∈ files.filter (fun f => f.path == path) := by rw [h]; simp
  exact beq_iff_eq.mp (List.mem_filter.mp hm).2

private theorem original_block_path (file : OriginalFile) (bs : List Block)
    (h : BlocksWritten file bs) (b : Block) (hb : b ∈ bs) : b.origin.path = file.path := by
  obtain ⟨_,_,_,_,_,_,_,_,sites⟩ := h
  exact (sites b hb).1

private theorem core_path {files : List OriginalFile} {root : String} {e : ReadEntry}
    (loaded : EntryReadWritten files root e) (b : Block) (hb : b ∈ e.core) :
    b.origin.path = root := by
  obtain ⟨bs,valid,_,eq⟩ := loaded.2.2.1
  rw [eq] at hb
  exact (original_block_path _ _ valid b (List.mem_of_mem_drop hb)).trans
    (selected_path loaded.2.1)

private theorem child_path {files : List OriginalFile} {root : String} {e : ReadEntry}
    (loaded : EntryReadWritten files root e) (c : DirectChild) (hc : c ∈ e.children)
    (b : Block) (hb : b ∈ c.blocks) : b.origin.path = c.name ++ ".yu" := by
  obtain ⟨_,_,_,_,_,picked,valid⟩ :=
    correspondence_mem_right loaded.2.2.2.1 hc
  exact (original_block_path _ _ valid b hb).trans (selected_path picked)

private theorem root_source_origin (b : Block) : (rootSourceBlock b).original = b := by
  unfold rootSourceBlock
  cases h : readImplIntro b with
  | none => rfl
  | some i => exact ((intro_exact b i).mp h).1

theorem static_block_paths {files : List OriginalFile} {q : OriginalOccurrence}
    {e : ReadEntry} {p : PackedEntry}
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (b : PackedBlock) (hm : b ∈ p.staticBlocks) :
    b.original.origin.path = q.path ∨
    ∃ c ∈ e.children, b.original.origin.path = c.name ++ ".yu" := by
  obtain ⟨s,rows,_,_,bs,_,_,_⟩ := packed
  have rootPath (r : Block) (inDecls : r ∈ s.rootDecls) :
      (rootSourceBlock r).original.origin.path = q.path := by
    rw [root_source_origin]
    exact core_path loaded r (rows.1.symm ▸ List.mem_append_left _ inDecls)
  have fromRoot (b : PackedBlock) (h : b ∈ s.rootDecls.map rootSourceBlock) :
      b.original.origin.path = q.path := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact rootPath r hr
  rw [bs] at hm
  simp only [List.mem_append] at hm
  rcases hm with (hp | hc) | hs
  · simp only [ScopedPrefix, List.mem_append] at hp
    rcases hp with (htop | henum) | hrest
    · exact Or.inl (fromRoot b ((List.takeWhile_prefix _).sublist.subset htop))
    · obtain ⟨enum,he,equal⟩ := List.mem_map.mp henum
      obtain ⟨c,hc,raw,hr,_,_,_,_,_,orig⟩ := scoped_enum_original rows he
      rw [← equal,orig.2]
      exact Or.inr ⟨c,hc,child_path loaded c hc raw hr⟩
    · exact Or.inl (fromRoot b (List.mem_of_mem_drop hrest))
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨c,mc,mb,_⟩ := scoped_impl_original rows hi
    exact Or.inr ⟨c,mc,child_path loaded c mc i.block mb⟩
  · simp only [ScopedSuffix,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl | rfl
    · exact Or.inl (core_path loaded _ (rows.1.symm ▸ (by simp [PackedBlock.literal])))
    · exact Or.inl (core_path loaded _ (rows.1.symm ▸ (by simp [PackedBlock.literal])))

/-- Exact static diagnostics do not change when the bytes of a path outside
the authored direct loads are replaced. All recorded tokens belong to
one of those original loaded files.
The named-path roster is unchanged; this is not a claim about inserting a
second candidate filename for a module edge. -/
theorem replace_unloaded_static_equal650 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : ReadEntry) (p : PackedEntry) (s : LoadedMethods)
    (path : String) (bytes : ByteArray)
    (loaded : EntryReadWritten files q.path e) (packed : PackedWritten e q p)
    (roster : LoadedMethodsWritten p s)
    (outside : path ≠ q.path ∧ ∀ c ∈ e.children, path ≠ c.name ++ ".yu") :
    readMethodFaults (replacePayload files path bytes) q = readMethodFaults files q := by
  have noToken (n : NameWindow) (hn : n ∈ s.tokens) : path ≠ n.site.path := by
    obtain ⟨b,hb,eq⟩ := loaded_token_origin650 p s roster n hn
    rw [eq]
    rcases static_block_paths loaded packed b hb with e | ⟨c,hc,e⟩
    · exact e.symm ▸ outside.1
    · rw [e]
      exact outside.2 c hc
  have lp1 := (lexical_pack_exact files q p).mpr ⟨e,loaded,packed⟩
  have lp2 := (lexical_pack_exact (replacePayload files path bytes) q p).mpr
    ⟨e,replace_unloaded_entry_written files q.path path e bytes loaded outside,packed⟩
  have rs := (read_loaded_methods_exact p s).mpr roster
  have filters (n : NameWindow) (hn : n ∈ s.tokens) :
      WindowInOriginal (replacePayload files path bytes) n.name.toUTF8 n.site ↔
        WindowInOriginal files n.name.toUTF8 n.site := by
    unfold WindowInOriginal
    rw [replaced_other_path_filter _ _ _ _ (noToken n hn)]
  have equalChecked :
      s.tokens.all (checksName (replacePayload files path bytes)) =
        s.tokens.all (checksName files) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, checks_name_exact]
    exact ⟨fun all n hn => (filters n hn).mp (all n hn),
      fun all n hn => (filters n hn).mpr (all n hn)⟩
  simp only [readMethodFaults,Option.bind_eq_bind,lp1,lp2,rs,Option.bind_some,equalChecked]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
