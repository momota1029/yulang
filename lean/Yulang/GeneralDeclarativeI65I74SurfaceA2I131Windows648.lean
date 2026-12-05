import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Goal648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

/-- A lexical prefix erasure gives a literal byte decomposition of the
same original string. It is not a reparsing of the remainder as origin. -/
theorem unframe_prefix_written648 {source prefixText tail : String}
    (ok : unframe source prefixText "" = some tail) :
    source = prefixText ++ tail := by
  unfold unframe at ok
  obtain ⟨cs,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  unfold stripListPrefix at h
  split at h
  next eq =>
    have e := (beq_iff_eq.mp eq)
    have d := Option.some.inj h
    have t : String.ofList cs = tail := by
      simpa [stripListPrefix] using ok
    calc
      source = String.ofList source.toList := String.ofList_toList.symm
      _ = String.ofList (prefixText.toList ++ cs) := by
        rw [← e,← d,List.take_append_drop]
      _ = prefixText ++ tail := by simp [String.ofList_append,t]
  · contradiction

theorem impl_prefix_preserved648 {block : Block} {decl : ImplSlice}
    (h : IntroWritten block decl) : ∃ prefixText,
      block.text = prefixText ++ decl.spelling ∧ prefixText.utf8ByteSize = decl.skip := by
  rcases decl with ⟨v,sp,k,b⟩
  cases v
  · obtain ⟨_,_,_,_,_,rfl,rfl⟩ := h
    exact ⟨"",by simp,rfl⟩
  · obtain ⟨_,_,_,_,r,rfl⟩ := h
    exact ⟨"my ",unframe_prefix_written648 r,rfl⟩
  · obtain ⟨_,_,r,rfl⟩ := h
    exact ⟨"our ",unframe_prefix_written648 r,rfl⟩
  · obtain ⟨_,_,_,r,rfl⟩ := h
    exact ⟨"pub ",unframe_prefix_written648 r,rfl⟩

theorem enum_prefix_preserved648 {c : DirectChild} {block : Block}
    {e : (String × String) × PackedBlock} (h : ChildExportWritten c block e) :
    e.2.original = block ∧ block.text = "pub " ++ e.2.text ∧ e.2.dropBytes = 4 := by
  obtain ⟨t,_,_,fr,_,_,pack⟩ := h
  rw [pack]
  exact ⟨rfl,unframe_prefix_written648 fr,rfl⟩

/-- Byte transport through a stripped lexical prefix, counted in bytes
rather than characters, with a complete original-block equation. This
never equates source identity on the strength of matching spellings. -/
theorem subwindow_after_prefix648 (file head normalized : ByteArray)
    (oLo oHi wLo wHi : Nat)
    (blk : file.extract oLo oHi = head ++ normalized)
    (nonempty : oLo ≤ oHi) (inside : head.size+wHi ≤ oHi-oLo) :
    file.extract (oLo+head.size+wLo) (oLo+head.size+wHi) =
      normalized.extract wLo wHi := by
  have hi : oLo+(head.size+wHi) ≤ oHi := by omega
  have core := congrArg (fun b : ByteArray => b.extract (head.size+wLo) (head.size+wHi)) blk
  rw [ByteArray.extract_extract, Nat.min_eq_left hi, ByteArray.extract_append_size_add] at core
  simpa only [Nat.add_assoc] using core

/-- Matching the visible segment is equivalent to authored same-band
visibility for its concrete child impl row. Neither match nor K2 is used. -/
theorem child_visibility_gate648 (s : ScopeRows) (i : ImplSlice) :
    i ∈ s.childImpls.filter viewedFromEntry ↔
      i ∈ s.childImpls ∧ (i.introVis = .our ∨ i.introVis = .pub) := by
  simp [viewed_from_entry_exact]

/-- A source view factors into entry/enum prefix, visible direct-child
rows, and the terminal source. The static view keeps all child rows. -/
theorem projected_child_segments648 {e : ReadEntry} {q : OriginalOccurrence} {p : PackedEntry}
    (h : PackedWritten e q p) : ∃ (s : ScopeRows) (vis : List ImplSlice),
      ScopeRowsWritten e s ∧ ScopeConditions e q s ∧
      (∀ i, i ∈ vis ↔ i ∈ s.childImpls ∧ (i.introVis = .our ∨ i.introVis = .pub)) ∧
      p.blocks = ScopedPrefix s ++ vis.map ImplSlice.packed ++ ScopedSuffix s ∧
      p.staticBlocks = ScopedPrefix s ++ s.childImpls.map ImplSlice.packed ++ ScopedSuffix s := by
  obtain ⟨s,rows,cond,br,st,_,_,_⟩ := h
  exact ⟨s,s.childImpls.filter viewedFromEntry,rows,cond,child_visibility_gate648 s,br,st⟩

/-- Byte length of the written block prefix, including the separator
between each prefix block and the following block. -/
def packBytePrefix648 : List PackedBlock → Nat
  | [] => 0
  | b :: bs => b.text.utf8ByteSize + 2 + packBytePrefix648 bs

private theorem packed_emit_decompose648 (before : List PackedBlock) (block : PackedBlock)
    (after : List PackedBlock) :
    ∃ prefixText suffixText, prefixText.utf8ByteSize = packBytePrefix648 before ∧
      String.intercalate "\n\n" ((before ++ block :: after).map (·.text)) ++ "\n" =
        prefixText ++ block.text ++ suffixText := by
  induction before with
  | nil =>
    cases after with
    | nil => exact ⟨"","\n",rfl,by simp⟩
    | cons a as =>
      refine ⟨"","\n\n" ++ String.intercalate "\n\n" ((a::as).map (·.text)) ++ "\n",rfl,?_⟩
      simp [String.intercalate_cons_cons,String.append_assoc]
  | cons a as ih =>
    obtain ⟨prefixText,suffixText,h,e⟩ := ih
    refine ⟨a.text ++ "\n\n" ++ prefixText,suffixText,?_,?_⟩
    · have sep : "\n\n".utf8ByteSize = 2 := rfl
      simp [packBytePrefix648,String.utf8ByteSize_append,h,sep]
    · rw [List.cons_append,List.map_cons,
        String.intercalate_cons_of_ne_nil (by simp : (as ++ block :: after).map (·.text) ≠ [])]
      calc
        _ = (a.text ++ "\n\n") ++ (String.intercalate "\n\n"
              ((as ++ block :: after).map (·.text)) ++ "\n") := by simp [String.append_assoc]
        _ = _ := by rw [e]; simp [String.append_assoc]

theorem packed_subwindow648 {p : PackedEntry} {before after : List PackedBlock} {b : PackedBlock}
    (parts : p.blocks = before ++ b :: after) {wLo wHi : Nat}
    (hi : wHi ≤ b.text.utf8ByteSize) :
    p.emit.toUTF8.extract (packBytePrefix648 before+wLo) (packBytePrefix648 before+wHi) =
      b.text.toUTF8.extract wLo wHi := by
  obtain ⟨pre,tail,sz,e⟩ := packed_emit_decompose648 before b after
  have ee : p.emit.toUTF8 = pre.toUTF8 ++ (b.text.toUTF8 ++ tail.toUTF8) := by
    simp only [PackedEntry.emit,parts,e,String.toUTF8_eq_toByteArray,
      String.toByteArray_append,ByteArray.append_assoc]
  have szpre : pre.toUTF8.size = packBytePrefix648 before := by
    simpa only [String.toUTF8_eq_toByteArray,String.size_toByteArray] using sz
  have hi' : wHi ≤ b.text.toUTF8.size := by
    simpa only [String.toUTF8_eq_toByteArray,String.size_toByteArray] using hi
  rw [ee,← szpre,ByteArray.extract_append_size_add,ByteArray.extract_append,
    Nat.sub_eq_zero_of_le hi']
  have empty : tail.toUTF8.extract (wLo-b.text.toUTF8.size) 0 = ByteArray.empty :=
    ByteArray.extract_eq_empty_iff.mpr (by simp)
  rw [empty]
  simp

/-- A projected block has a specific unique source file and an original
prefix decomposition. This certificate never relies on semantic outputs. -/
def PackedBlockOrigin (files : List OriginalFile) (b : PackedBlock) : Prop :=
  ∃ file prefixText,
    files.filter (fun f => f.path == b.original.origin.path) = [file] ∧
    IsOriginalBlock file b.original ∧ b.original.text = prefixText ++ b.text ∧
    b.dropBytes = prefixText.utf8ByteSize

private theorem written_block_mem648 {f : OriginalFile} {bs : List Block} {b : Block}
    (read : BlocksWritten f bs) (mem : b ∈ bs) : IsOriginalBlock f b := by
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := read
  exact all b mem

private theorem align_file_pick648 {files : List OriginalFile} {f : OriginalFile} {path : String}
    {b : Block} (pick : files.filter (fun a => a.path == path) = [f])
    (block : IsOriginalBlock f b) :
    files.filter (fun a => a.path == b.origin.path) = [f] := by
  have m : f ∈ files.filter (fun a => a.path == path) := by rw [pick]; simp
  have e : f.path = path := beq_iff_eq.mp (List.mem_filter.mp m).2
  simpa only [block.1,e] using pick

theorem authentic_root_block648 {files : List OriginalFile} {q : OriginalOccurrence}
    {entry : ReadEntry} {b : Block}
    (rd : EntryReadWritten files q.path entry) (mem : b ∈ entry.core) :
    files.filter (fun f => f.path == b.origin.path) = [entry.file] ∧
    IsOriginalBlock entry.file b := by
  obtain ⟨_,pick,⟨bs,raw,_,eq⟩,_⟩ := rd
  have src : b ∈ bs := List.mem_of_mem_drop (eq ▸ mem)
  have old := written_block_mem648 raw src
  exact ⟨align_file_pick648 pick old,old⟩

theorem authentic_child_block648 {files : List OriginalFile} {q : OriginalOccurrence}
    {entry : ReadEntry} {child : DirectChild} {b : Block}
    (rd : EntryReadWritten files q.path entry) (inChild : child ∈ entry.children)
    (mem : b ∈ child.blocks) :
    files.filter (fun f => f.path == b.origin.path) = [child.file] ∧
    IsOriginalBlock child.file b := by
  obtain ⟨_,_,_,cor,_⟩ := rd
  obtain ⟨_,_,_,_,_,pick,raw⟩ := correspondence_mem_right cor inChild
  have old := written_block_mem648 raw mem
  exact ⟨align_file_pick648 pick old,old⟩

theorem literal_pack_origin648 {files : List OriginalFile} {b : Block} {file : OriginalFile}
    (pick : files.filter (fun f => f.path == b.origin.path) = [file])
    (auth : IsOriginalBlock file b) : PackedBlockOrigin files (PackedBlock.literal b) :=
  ⟨file,"",pick,auth,by simp [PackedBlock.literal],rfl⟩

theorem impl_pack_origin648 {files : List OriginalFile} {b : Block} {i : ImplSlice} {file : OriginalFile}
    (pick : files.filter (fun f => f.path == b.origin.path) = [file])
    (auth : IsOriginalBlock file b) (intro_ : IntroWritten b i) :
    PackedBlockOrigin files i.packed := by
  obtain ⟨prefixText,h,len⟩ := impl_prefix_preserved648 intro_
  have eq : i.block = b := intro_.1
  exact ⟨file,prefixText,by simpa only [ImplSlice.packed,eq] using pick,
    by simpa only [ImplSlice.packed,eq] using auth,
    by simpa only [ImplSlice.packed,eq] using h,len.symm⟩

theorem projected_block_origin648 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} (well : EntryProjectionWritten files q p) {b : PackedBlock}
    (mem : b ∈ p.blocks) : PackedBlockOrigin files b := by
  obtain ⟨e,rd,pack,_⟩ := well
  obtain ⟨s,visible,rows,_,visibleEq,eq,_⟩ := projected_child_segments648 pack
  have inCore (raw : Block) (h : raw ∈ s.rootDecls ++ [s.recur,s.calls]) :
      raw ∈ e.core := rows.1.symm ▸ h
  have root (raw : Block) (h : raw ∈ s.rootDecls) :
      PackedBlockOrigin files (rootSourceBlock raw) := by
    obtain ⟨pick,exactB⟩ := authentic_root_block648 rd (inCore raw (List.mem_append_left _ h))
    unfold rootSourceBlock
    cases k : readImplIntro raw with
    | none => exact literal_pack_origin648 pick exactB
    | some impl => exact impl_pack_origin648 pick exactB ((intro_exact _ _).mp k)
  rw [eq] at mem
  rcases List.mem_append.mp mem with first|last
  · rcases List.mem_append.mp first with prefix_|inside
    · unfold ScopedPrefix at prefix_
      rcases List.mem_append.mp prefix_ with a|c
      · rcases List.mem_append.mp a with head|imports
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((List.takeWhile_sublist (fun (b : PackedBlock) => b.text.startsWith "struct ")).subset head)
          exact root x hx
        · obtain ⟨item,inItem,rfl⟩ := List.mem_map.mp imports
          obtain ⟨child,inChild,old,inOld,ex⟩ := scoped_enum_original rows inItem
          obtain ⟨pick,exactOld⟩ := authentic_child_block648 rd inChild inOld
          obtain ⟨a,shape,l⟩ := enum_prefix_preserved648 ex
          exact ⟨child.file,"pub ",by simpa only [a] using pick,
            by simpa only [a] using exactOld,by simpa only [a] using shape,by rw [l]; rfl⟩
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop c)
        exact root x hx
    · obtain ⟨impl,seen,rfl⟩ := List.mem_map.mp inside
      obtain ⟨child,inChild,fromBlock,intro_⟩ := scoped_impl_original rows ((visibleEq impl).mp seen).1
      obtain ⟨a,b⟩ := authentic_child_block648 rd inChild fromBlock
      exact impl_pack_origin648 a b intro_
  · simp only [ScopedSuffix,List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl|rfl
    · obtain ⟨a,b⟩ := authentic_root_block648 rd (inCore s.recur (List.mem_append_right _ (by simp)))
      exact literal_pack_origin648 a b
    · obtain ⟨a,b⟩ := authentic_root_block648 rd (inCore s.calls (List.mem_append_right _ (by simp)))
      exact literal_pack_origin648 a b

private theorem window_at_packed_offset648 {files : List OriginalFile} {p : PackedEntry}
    {span : Site} {b : PackedBlock} {after : List PackedBlock} {origin : FileSite}
    (before : List PackedBlock) (base : Nat)
    (fits : base + packBytePrefix648 before ≤ span.lo)
    (h : BlockWindowWritten files p.emit span b (base+packBytePrefix648 before) origin) :
    PackedWindowWritten files p.emit span (before ++ b :: after) base origin := by
  induction before generalizing base with
  | nil => exact Or.inl (by simpa [packBytePrefix648] using h)
  | cons a as ih =>
    right
    have sum : base+packBytePrefix648 (a::as) =
        (base+a.text.utf8ByteSize+2) + packBytePrefix648 as := by
      simp [packBytePrefix648,Nat.add_assoc]
    rw [sum] at fits h
    exact ⟨by omega,ih _ fits h⟩

/-- Every nonempty byte subwindow inside one authentic packed block
relocates. Proving that the old physical positions are inside those
blocks is separate from this UTF-8 transport. -/
theorem relocate_inside_authentic648 {files : List OriginalFile} {p : PackedEntry}
    {before after : List PackedBlock} {b : PackedBlock}
    (parts : p.blocks = before ++ b :: after) (auth : PackedBlockOrigin files b)
    (wLo wHi : Nat) (order : wLo < wHi) (hi : wHi ≤ b.text.utf8ByteSize) :
    ∃ s, OriginalSiteWritten files p
      ⟨packBytePrefix648 before+wLo, packBytePrefix648 before+wHi⟩ s := by
  let base := packBytePrefix648 before
  let span : Site := ⟨base+wLo,base+wHi⟩
  let ls := b.original.origin
  obtain ⟨file,head,unique,⟨_,lo0,hi0,leq⟩,textEq,dropEq⟩ := auth
  have authored : file.bytes.extract ls.lo ls.hi = head.toUTF8 ++ b.text.toUTF8 := by
    simpa only [ls,textEq,String.toUTF8_eq_toByteArray,String.toByteArray_append] using leq
  have nsize : b.original.text.toUTF8.size = ls.hi-ls.lo := by
    have h := congrArg ByteArray.size leq
    rw [ByteArray.size_extract,Nat.min_eq_left hi0] at h
    exact h.symm
  have ahead : head.toUTF8.size = b.dropBytes := by
    simpa only [String.size_toByteArray,String.toUTF8_eq_toByteArray] using dropEq.symm
  have ends : b.dropBytes+wHi ≤ ls.hi-ls.lo := by
    rw [textEq,String.toUTF8_eq_toByteArray,String.toByteArray_append,ByteArray.size_append,
      ← String.toUTF8_eq_toByteArray,← String.toUTF8_eq_toByteArray,ahead,
      String.toUTF8_eq_toByteArray,String.size_toByteArray] at nsize
    omega
  let target : FileSite := ⟨ls.path,ls.row,ls.lo+b.dropBytes+wLo,ls.lo+b.dropBytes+wHi⟩
  have expected : file.bytes.extract target.lo target.hi = p.emit.toUTF8.extract span.lo span.hi := by
    rw [packed_subwindow648 parts hi]
    have bound : head.toUTF8.size+wHi ≤ ls.hi-ls.lo := by rwa [ahead]
    have h := subwindow_after_prefix648 file.bytes head.toUTF8 b.text.toUTF8 ls.lo ls.hi wLo wHi
      authored (Nat.le_of_lt lo0) bound
    simpa only [target,ahead] using h
  have loc1 : target.lo < target.hi := by change ls.lo+b.dropBytes+wLo < ls.lo+b.dropBytes+wHi; omega
  have loc2 : target.hi ≤ ls.hi := by change ls.lo+b.dropBytes+wHi ≤ ls.hi; omega
  have h : BlockWindowWritten files p.emit span b base target := by
    unfold BlockWindowWritten
    refine ⟨by change base ≤ base+wLo; omega,by change base+wLo < base+wHi; omega,
      by change base+wHi ≤ base+b.text.utf8ByteSize; omega,?_,loc2,
      ⟨file,unique,loc1,Nat.le_trans loc2 hi0,expected⟩⟩
    simp [target,span,ls]
  have fromBlock : PackedWindowWritten files p.emit span p.blocks 0 target := by
    rw [parts]
    apply window_at_packed_offset648 before 0
    · change 0 + base ≤ base+wLo
      omega
    · simpa only [Nat.zero_add] using h
  unfold OriginalSiteWritten
  by_cases c : target.path = p.call.path ∧ p.call.lo ≤ target.lo ∧ target.hi ≤ p.call.hi
  · exact ⟨{target with row := p.call.row},target,fromBlock,Or.inl ⟨c,rfl⟩⟩
  · exact ⟨target,target,fromBlock,Or.inr ⟨c,rfl⟩⟩

/-- Site relocation is total for a nonempty physical window contained
in a specific projected block. The final compiler correspondence must
show that its internally constructed sites are of this form. -/
theorem each_projected_block_subwindow648 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} (well : EntryProjectionWritten files q p)
    {before after : List PackedBlock} {b : PackedBlock}
    (parts : p.blocks = before ++ b :: after)
    (lo hi : Nat) (nonempty : lo < hi) (lim : hi ≤ b.text.utf8ByteSize) :
    ∃ s, relocate files p ⟨packBytePrefix648 before+lo,packBytePrefix648 before+hi⟩ = some s := by
  have within : b ∈ p.blocks := by rw [parts]; simp
  obtain ⟨s,w⟩ := relocate_inside_authentic648 parts (projected_block_origin648 well within) lo hi nonempty lim
  exact ⟨s,(original_site_exact _ _ _ _).mpr w⟩

/-- Strict proof of the complete reverse half, without any hidden
forward or trace-existence hypothesis. -/
theorem frozen_reverse648 (files : List OriginalFile) (q : OriginalOccurrence) :
    ∀ out, checkPilot648 files q out = true →
      ∃ p src r w, EntryProjectionWritten files q p ∧
        SourceWritten645 p.emit.toUTF8 p.blocks.length src ∧
        AnswerWritten646 p.emit.toUTF8 p.blocks.length src r w ∧
        TracedAnswerWritten files p r w out :=
  pilot_reverse files q

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
