import Audit.I136C651LiteralRoster

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000

private theorem slice_within_original651 (files : List OriginalFile) (f : OriginalFile)
    (block : Block) (site : FileSite) (lo hi : Nat) (token : String)
    (pick : files.filter (fun e => e.path == site.path) = [f])
    (orig : IsOriginalBlock f block)
    (atLo : site.lo = block.origin.lo + lo) (atHi : site.hi = block.origin.lo + hi)
    (positive : site.lo < site.hi) (within : site.hi ≤ block.origin.hi)
    (word : block.text.toUTF8.extract lo hi = token.toUTF8) :
    WindowInOriginal files token.toUTF8 site := by
  refine ⟨f,pick,positive,Nat.le_trans within orig.2.2.1,?_⟩
  have eq := ByteArray.extract_extract (a := f.bytes) (i := block.origin.lo)
    (j := block.origin.hi) (k := lo) (l := hi)
  rw [← atLo, ← atHi, Nat.min_eq_left within, orig.2.2.2] at eq
  exact eq.symm.trans word

private theorem original_member651 {f : OriginalFile} {bs : List Block}
    (h : BlocksWritten f bs) {b : Block} (m : b ∈ bs) : IsOriginalBlock f b := by
  obtain ⟨_,_,_,_,_,_,_,_,orig⟩ := h
  exact orig b m

private def auditEntryAt6651 : Block := ⟨"role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"",⟨"entry.yu",6,105,200⟩⟩
private theorem auditEntryAt6651_original : IsOriginalBlock auditEntry auditEntryAt6651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt6651])

private def auditEntryAt7651 : Block := ⟨"role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"",⟨"entry.yu",7,202,308⟩⟩
private theorem auditEntryAt7651_original : IsOriginalBlock auditEntry auditEntryAt7651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt7651])

private def auditEntryAt8651 : Block := ⟨"role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out",⟨"entry.yu",8,310,379⟩⟩
private theorem auditEntryAt8651_original : IsOriginalBlock auditEntry auditEntryAt8651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt8651])

private def auditEntryAt13651 : Block := ⟨"role Render 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",13,698,744⟩⟩
private theorem auditEntryAt13651_original : IsOriginalBlock auditEntry auditEntryAt13651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt13651])

private def auditEntryAt14651 : Block := ⟨"role AuditOne 'x:\n    our x.audit: () -> str",⟨"entry.yu",14,746,790⟩⟩
private theorem auditEntryAt14651_original : IsOriginalBlock auditEntry auditEntryAt14651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt14651])

private def auditEntryAt15651 : Block := ⟨"role AuditPair 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",15,792,841⟩⟩
private theorem auditEntryAt15651_original : IsOriginalBlock auditEntry auditEntryAt15651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt15651])

private def auditEntryAt16651 : Block := ⟨"role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"",⟨"entry.yu",16,843,925⟩⟩
private theorem auditEntryAt16651_original : IsOriginalBlock auditEntry auditEntryAt16651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt16651])

private def auditEntryAt17651 : Block := ⟨"role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"",⟨"entry.yu",17,927,1013⟩⟩
private theorem auditEntryAt17651_original : IsOriginalBlock auditEntry auditEntryAt17651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt17651])

private def auditEntryAt18651 : Block := ⟨"role Unrelated 'x 'y:\n    our x.alternate: 'y -> str",⟨"entry.yu",18,1015,1067⟩⟩
private theorem auditEntryAt18651_original : IsOriginalBlock auditEntry auditEntryAt18651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt18651])

private def auditEntryAt9651 : Block := ⟨"impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"",⟨"entry.yu",9,381,444⟩⟩
private theorem auditEntryAt9651_original : IsOriginalBlock auditEntry auditEntryAt9651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt9651])

private def auditEntryAt10651 : Block := ⟨"impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"",⟨"entry.yu",10,446,509⟩⟩
private theorem auditEntryAt10651_original : IsOriginalBlock auditEntry auditEntryAt10651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt10651])

private def auditEntryAt11651 : Block := ⟨"impl Settle grain",⟨"entry.yu",11,511,528⟩⟩
private theorem auditEntryAt11651_original : IsOriginalBlock auditEntry auditEntryAt11651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt11651])

private def auditEntryAt12651 : Block := ⟨"impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue",⟨"entry.yu",12,530,696⟩⟩
private theorem auditEntryAt12651_original : IsOriginalBlock auditEntry auditEntryAt12651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt12651])

private def auditWinnerAt0651 : Block := ⟨"our impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"",⟨"winner.yu",0,0,71⟩⟩
private theorem auditWinnerAt0651_original : IsOriginalBlock auditWinner auditWinnerAt0651 := by
  exact original_member651 auditWinner_blocks_written (by simp [auditWinnerBlocks,auditWinnerAt0651])

private def auditBadAt0651 : Block := ⟨"my impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"",⟨"spare.yu",0,0,57⟩⟩
private theorem auditBadAt0651_original : IsOriginalBlock auditBad auditBadAt0651 := by
  exact original_member651 auditBad_blocks_written (by simp [auditBadBlocks,auditBadAt0651])

private def auditBadAt1651 : Block := ⟨"my impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"",⟨"spare.yu",1,59,152⟩⟩
private theorem auditBadAt1651_original : IsOriginalBlock auditBad auditBadAt1651 := by
  exact original_member651 auditBad_blocks_written (by simp [auditBadBlocks,auditBadAt1651])

private def auditEntryAt20651 : Block := ⟨"my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)",⟨"entry.yu",20,1107,1202⟩⟩
private theorem auditEntryAt20651_original : IsOriginalBlock auditEntry auditEntryAt20651 := by
  exact original_member651 auditEntry_blocks_written (by simp [auditEntryBlocks,auditEntryAt20651])

private theorem audit_name_0 :
    WindowInOriginal auditFiles651 "Rise".toUTF8 ⟨"entry.yu",6,110,114⟩ := by
  exact slice_within_original651 _ _ _ _ 5 9 "Rise" rfl auditEntryAt6651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_1 :
    WindowInOriginal auditFiles651 "rise".toUTF8 ⟨"entry.yu",6,151,155⟩ := by
  exact slice_within_original651 _ _ _ _ 46 50 "rise" rfl auditEntryAt6651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_2 :
    WindowInOriginal auditFiles651 "Settle".toUTF8 ⟨"entry.yu",7,207,213⟩ := by
  exact slice_within_original651 _ _ _ _ 5 11 "Settle" rfl auditEntryAt7651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_3 :
    WindowInOriginal auditFiles651 "settle".toUTF8 ⟨"entry.yu",7,250,256⟩ := by
  exact slice_within_original651 _ _ _ _ 48 54 "settle" rfl auditEntryAt7651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_4 :
    WindowInOriginal auditFiles651 "Pack".toUTF8 ⟨"entry.yu",8,315,319⟩ := by
  exact slice_within_original651 _ _ _ _ 5 9 "Pack" rfl auditEntryAt8651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_5 :
    WindowInOriginal auditFiles651 "pack".toUTF8 ⟨"entry.yu",8,364,368⟩ := by
  exact slice_within_original651 _ _ _ _ 54 58 "pack" rfl auditEntryAt8651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_6 :
    WindowInOriginal auditFiles651 "Render".toUTF8 ⟨"entry.yu",13,703,709⟩ := by
  exact slice_within_original651 _ _ _ _ 5 11 "Render" rfl auditEntryAt13651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_7 :
    WindowInOriginal auditFiles651 "render".toUTF8 ⟨"entry.yu",13,727,733⟩ := by
  exact slice_within_original651 _ _ _ _ 29 35 "render" rfl auditEntryAt13651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_8 :
    WindowInOriginal auditFiles651 "AuditOne".toUTF8 ⟨"entry.yu",14,751,759⟩ := by
  exact slice_within_original651 _ _ _ _ 5 13 "AuditOne" rfl auditEntryAt14651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_9 :
    WindowInOriginal auditFiles651 "audit".toUTF8 ⟨"entry.yu",14,774,779⟩ := by
  exact slice_within_original651 _ _ _ _ 28 33 "audit" rfl auditEntryAt14651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_10 :
    WindowInOriginal auditFiles651 "AuditPair".toUTF8 ⟨"entry.yu",15,797,806⟩ := by
  exact slice_within_original651 _ _ _ _ 5 14 "AuditPair" rfl auditEntryAt15651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_11 :
    WindowInOriginal auditFiles651 "render".toUTF8 ⟨"entry.yu",15,824,830⟩ := by
  exact slice_within_original651 _ _ _ _ 32 38 "render" rfl auditEntryAt15651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_12 :
    WindowInOriginal auditFiles651 "DefaultAudit".toUTF8 ⟨"entry.yu",16,848,860⟩ := by
  exact slice_within_original651 _ _ _ _ 5 17 "DefaultAudit" rfl auditEntryAt16651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_13 :
    WindowInOriginal auditFiles651 "audit".toUTF8 ⟨"entry.yu",16,875,880⟩ := by
  exact slice_within_original651 _ _ _ _ 32 37 "audit" rfl auditEntryAt16651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_14 :
    WindowInOriginal auditFiles651 "DefaultPair".toUTF8 ⟨"entry.yu",17,932,943⟩ := by
  exact slice_within_original651 _ _ _ _ 5 16 "DefaultPair" rfl auditEntryAt17651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_15 :
    WindowInOriginal auditFiles651 "render".toUTF8 ⟨"entry.yu",17,961,967⟩ := by
  exact slice_within_original651 _ _ _ _ 34 40 "render" rfl auditEntryAt17651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_16 :
    WindowInOriginal auditFiles651 "Unrelated".toUTF8 ⟨"entry.yu",18,1020,1029⟩ := by
  exact slice_within_original651 _ _ _ _ 5 14 "Unrelated" rfl auditEntryAt18651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_17 :
    WindowInOriginal auditFiles651 "alternate".toUTF8 ⟨"entry.yu",18,1047,1056⟩ := by
  exact slice_within_original651 _ _ _ _ 32 41 "alternate" rfl auditEntryAt18651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_18 :
    WindowInOriginal auditFiles651 "Rise".toUTF8 ⟨"entry.yu",9,386,390⟩ := by
  exact slice_within_original651 _ _ _ _ 5 9 "Rise" rfl auditEntryAt9651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_19 :
    WindowInOriginal auditFiles651 "rise".toUTF8 ⟨"entry.yu",9,430,434⟩ := by
  exact slice_within_original651 _ _ _ _ 49 53 "rise" rfl auditEntryAt9651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_20 :
    WindowInOriginal auditFiles651 "Rise".toUTF8 ⟨"entry.yu",10,451,455⟩ := by
  exact slice_within_original651 _ _ _ _ 5 9 "Rise" rfl auditEntryAt10651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_21 :
    WindowInOriginal auditFiles651 "rise".toUTF8 ⟨"entry.yu",10,495,499⟩ := by
  exact slice_within_original651 _ _ _ _ 49 53 "rise" rfl auditEntryAt10651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_22 :
    WindowInOriginal auditFiles651 "Settle".toUTF8 ⟨"entry.yu",11,516,522⟩ := by
  exact slice_within_original651 _ _ _ _ 5 11 "Settle" rfl auditEntryAt11651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_23 :
    WindowInOriginal auditFiles651 "Pack".toUTF8 ⟨"entry.yu",12,535,539⟩ := by
  exact slice_within_original651 _ _ _ _ 5 9 "Pack" rfl auditEntryAt12651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_24 :
    WindowInOriginal auditFiles651 "pack".toUTF8 ⟨"entry.yu",12,675,679⟩ := by
  exact slice_within_original651 _ _ _ _ 145 149 "pack" rfl auditEntryAt12651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_25 :
    WindowInOriginal auditFiles651 "Render".toUTF8 ⟨"winner.yu",0,9,15⟩ := by
  exact slice_within_original651 _ _ _ _ 9 15 "Render" rfl auditWinnerAt0651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_26 :
    WindowInOriginal auditFiles651 "render".toUTF8 ⟨"winner.yu",0,47,53⟩ := by
  exact slice_within_original651 _ _ _ _ 47 53 "render" rfl auditWinnerAt0651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_27 :
    WindowInOriginal auditFiles651 "AuditOne".toUTF8 ⟨"spare.yu",0,8,16⟩ := by
  exact slice_within_original651 _ _ _ _ 8 16 "AuditOne" rfl auditBadAt0651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_28 :
    WindowInOriginal auditFiles651 "audit".toUTF8 ⟨"spare.yu",0,34,39⟩ := by
  exact slice_within_original651 _ _ _ _ 34 39 "audit" rfl auditBadAt0651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_29 :
    WindowInOriginal auditFiles651 "AuditOne".toUTF8 ⟨"spare.yu",1,67,75⟩ := by
  exact slice_within_original651 _ _ _ _ 8 16 "AuditOne" rfl auditBadAt1651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_30 :
    WindowInOriginal auditFiles651 "audit".toUTF8 ⟨"spare.yu",1,94,99⟩ := by
  exact slice_within_original651 _ _ _ _ 35 40 "audit" rfl auditBadAt1651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

private theorem audit_name_31 :
    WindowInOriginal auditFiles651 "wrong".toUTF8 ⟨"spare.yu",1,131,136⟩ := by
  exact slice_within_original651 _ _ _ _ 72 77 "wrong" rfl auditBadAt1651_original
    rfl rfl (by decide) (by decide) (by decide +kernel)

theorem audit_tokens_written651 :
    LoadedTokenWindowsWritten auditFiles651 auditRoster651 := by
  intro n hn
  simp only [LoadedMethods.tokens,auditRoster651,auditRoles651,auditImpls651,List.flatMap_cons,List.flatMap_nil,
    List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact audit_name_0
  · exact audit_name_1
  · exact audit_name_2
  · exact audit_name_3
  · exact audit_name_4
  · exact audit_name_5
  · exact audit_name_6
  · exact audit_name_7
  · exact audit_name_8
  · exact audit_name_9
  · exact audit_name_10
  · exact audit_name_11
  · exact audit_name_12
  · exact audit_name_13
  · exact audit_name_14
  · exact audit_name_15
  · exact audit_name_16
  · exact audit_name_17
  · exact audit_name_18
  · exact audit_name_19
  · exact audit_name_20
  · exact audit_name_21
  · exact audit_name_22
  · exact audit_name_23
  · exact audit_name_24
  · exact audit_name_25
  · exact audit_name_26
  · exact audit_name_27
  · exact audit_name_28
  · exact audit_name_29
  · exact audit_name_30
  · exact audit_name_31

theorem audit_terminal_exact651 : auditPack651.call = ⟨"entry.yu",21,1145,1202⟩ := by
  rfl

theorem audit_occurrence_written651 : OccurrenceWritten auditFiles651 auditPack651.call := by
  rw [audit_terminal_exact651]
  let text := "my answer = ({slot: wind released}).render (cobalt::blue)"
  refine ⟨text,?_,decode_text651 text,?_⟩
  · exact slice_within_original651 _ _ _ _ 38 95 text rfl auditEntryAt20651_original
      rfl rfl (by decide) (by decide) (by decide +kernel)
  · exact audited_call_line651


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
