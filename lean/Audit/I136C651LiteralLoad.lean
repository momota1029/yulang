import Audit.I136C651LiteralBlocks
import Audit.I136C651Proof

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000

def auditFiles651 : List OriginalFile := [auditEntry,auditWinner,auditBad]
def auditSite651 : OriginalOccurrence := ⟨"entry.yu",21⟩

private def auditWin : DirectChild := ⟨"winner",⟨"entry.yu",0,0,11⟩,auditWinner,auditWinnerBlocks⟩
private def auditSpare : DirectChild := ⟨"spare",⟨"entry.yu",1,13,23⟩,auditBad,auditBadBlocks⟩

private def auditRead : ReadEntry :=
  ⟨auditEntry,auditEntryBlocks.take 2,[auditWin,auditSpare],[],auditEntryBlocks.drop 2⟩

private theorem audit_directives_exact651 :
    auditRead.directives =
      auditEntryBlocks.takeWhile (fun b => b.text.startsWith "mod " || b.text.startsWith "use ") := by
  have a : ("mod winner;".startsWith "mod " || "mod winner;".startsWith "use ") = true := by decide +kernel
  have b : ("mod spare;".startsWith "mod " || "mod spare;".startsWith "use ") = true := by decide +kernel
  have c : ("enum grain = sprout".startsWith "mod " || "enum grain = sprout".startsWith "use ") = false := by
    decide +kernel
  unfold auditRead auditEntryBlocks
  simp only [List.takeWhile_cons,a,b,c,ite_true,Bool.false_eq_true,ite_false]
  rfl

private theorem audit_mods_exact651 :
    (auditRead.directives.filter (·.text.startsWith "mod ")) = auditRead.directives := by
  have a : "mod winner;".startsWith "mod " = true := by decide +kernel
  have b : "mod spare;".startsWith "mod " = true := by decide +kernel
  change ([⟨"mod winner;",⟨"entry.yu",0,0,11⟩⟩,⟨"mod spare;",⟨"entry.yu",1,13,23⟩⟩] :
    List Block).filter (·.text.startsWith "mod ") = _
  simp only [List.filter_cons,a,b,ite_true,List.filter_nil]
  rfl

private theorem audit_uses_exact651 :
    (auditRead.directives.filter (·.text.startsWith "use ")) = [] := by
  have a : "mod winner;".startsWith "use " = false := by decide +kernel
  have b : "mod spare;".startsWith "use " = false := by decide +kernel
  change ([⟨"mod winner;",⟨"entry.yu",0,0,11⟩⟩,⟨"mod spare;",⟨"entry.yu",1,13,23⟩⟩] :
    List Block).filter (·.text.startsWith "use ") = _
  simp only [List.filter_cons,a,b,Bool.false_eq_true,ite_false,List.filter_nil]

private theorem audit_entry_written : EntryReadWritten auditFiles651 "entry.yu" auditRead := by
  refine ⟨⟨"entry","entry",by decide +kernel,by decide +kernel⟩,rfl,
    ⟨auditEntryBlocks,auditEntry_blocks_written,audit_directives_exact651,rfl⟩,?_,?_,?_⟩
  · rw [audit_mods_exact651]
    refine ⟨⟨⟨"winner",by decide +kernel,by decide +kernel,by decide +kernel⟩,
        rfl,by decide +kernel,rfl,auditWinner_blocks_written⟩,
      ⟨⟨"spare",by decide +kernel,by decide +kernel,by decide +kernel⟩,
        rfl,by decide +kernel,rfl,auditBad_blocks_written⟩,True.intro⟩
  · rw [audit_uses_exact651]
    exact True.intro
  · refine ⟨by decide +kernel,?_,?_,by simp [auditRead],?_⟩
    · intro c hc
      simp only [auditRead,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl <;> decide +kernel
    · intro c hc bb hb
      simp only [auditRead,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · simp only [auditWin,auditWinnerBlocks,List.mem_singleton] at hb
        subst bb
        decide +kernel
      · simp only [auditSpare,auditBadBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl | rfl <;> decide +kernel
    · intro empty
      cases empty

private def auditScope : ScopeRows :=
  ⟨(auditEntryBlocks.drop 2).take 17,⟨"my wind(v: cobalt) = {again: wind v}",⟨"entry.yu",19,1069,1105⟩⟩,⟨"my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)",⟨"entry.yu",20,1107,1202⟩⟩,
    "my released = [grain::sprout].pack ()",
    "my answer = ({slot: wind released}).render (cobalt::blue)",[],
    [⟨.our,"impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"",4,⟨"our impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"",⟨"winner.yu",0,0,71⟩⟩⟩,
     ⟨.my,"impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"",3,⟨"my impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"",⟨"spare.yu",0,0,57⟩⟩⟩,
     ⟨.my,"impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"",3,⟨"my impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"",⟨"spare.yu",1,59,152⟩⟩⟩]⟩

private theorem audit_scope_rows : ScopeRowsWritten auditRead auditScope := by
  refine ⟨rfl,by decide +kernel,?_,?_⟩
  · refine ⟨[[],[]],⟨?_,?_,True.intro⟩,rfl⟩
    · unfold ChildExportsWritten
      have filtered : (auditWin.blocks.filter (·.text.startsWith "pub enum ")) = [] := by decide +kernel
      rw [filtered]
      exact True.intro
    · unfold ChildExportsWritten
      have filtered : (auditSpare.blocks.filter (·.text.startsWith "pub enum ")) = [] := by decide +kernel
      rw [filtered]
      exact True.intro
  · change Corresponds IntroWritten
      ((auditRead.children.flatMap DirectChild.blocks).filter (fun b => !b.text.startsWith "pub enum "))
      auditScope.childImpls
    have filtered :
        ((auditRead.children.flatMap DirectChild.blocks).filter (fun b => !b.text.startsWith "pub enum ")) =
          auditWinnerBlocks ++ auditBadBlocks := by decide +kernel
    rw [filtered]
    refine ⟨(intro_exact _ _).mp (by decide +kernel),
      (intro_exact _ _).mp (by decide +kernel),
      (intro_exact _ _).mp (by decide +kernel),True.intro⟩

private theorem option_elim_zero651 (x : Option α) :
    x.elim false (fun _ => false) = false := by cases x <;> rfl

private theorem audit_scope_bounds : ScopeConditions auditRead auditSite651 auditScope := by
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,by decide +kernel,by decide +kernel,?_,?_,?_,?_,?_⟩
  · intro x hx
    cases hx
  · intro x hx
    cases hx
  · intro bb _mem
    apply option_elim_zero651
  · apply option_elim_zero651
  · intro i hi
    simp only [auditScope,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide +kernel

def auditPack651 : PackedEntry :=
  let s := auditScope
  let visible := s.childImpls.filter viewedFromEntry
  ⟨ScopedPrefix s ++ visible.map ImplSlice.packed ++ ScopedSuffix s,
   ScopedPrefix s ++ s.childImpls.map ImplSlice.packed ++ ScopedSuffix s,
   (s.rootDecls.filterMap readImplIntro).map (·.block.origin) ++ visible.map (·.block.origin),
   s.childExports.map (fun (k,b) => (k.2,b.original.origin)),ScopedCall auditSite651 s⟩

theorem audit_lexical_pack651 : LexicalPackWritten auditFiles651 auditSite651 auditPack651 :=
  ⟨auditRead,audit_entry_written,auditScope,audit_scope_rows,audit_scope_bounds,rfl,rfl,rfl,rfl,rfl⟩


def auditRootDecls651 : List Block := [
  ⟨"enum grain = sprout",⟨"entry.yu",2,25,44⟩⟩,
  ⟨"enum pebble = chip",⟨"entry.yu",3,46,64⟩⟩,
  ⟨"enum cobalt = blue",⟨"entry.yu",4,66,84⟩⟩,
  ⟨"enum ochre = gold",⟨"entry.yu",5,86,103⟩⟩,
  ⟨"role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"",⟨"entry.yu",6,105,200⟩⟩,
  ⟨"role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"",⟨"entry.yu",7,202,308⟩⟩,
  ⟨"role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out",⟨"entry.yu",8,310,379⟩⟩,
  ⟨"impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"",⟨"entry.yu",9,381,444⟩⟩,
  ⟨"impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"",⟨"entry.yu",10,446,509⟩⟩,
  ⟨"impl Settle grain",⟨"entry.yu",11,511,528⟩⟩,
  ⟨"impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue",⟨"entry.yu",12,530,696⟩⟩,
  ⟨"role Render 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",13,698,744⟩⟩,
  ⟨"role AuditOne 'x:\n    our x.audit: () -> str",⟨"entry.yu",14,746,790⟩⟩,
  ⟨"role AuditPair 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",15,792,841⟩⟩,
  ⟨"role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"",⟨"entry.yu",16,843,925⟩⟩,
  ⟨"role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"",⟨"entry.yu",17,927,1013⟩⟩,
  ⟨"role Unrelated 'x 'y:\n    our x.alternate: 'y -> str",⟨"entry.yu",18,1015,1067⟩⟩]

def auditStaticBlocks651 : List PackedBlock := [
  ⟨⟨"enum grain = sprout",⟨"entry.yu",2,25,44⟩⟩,0,"enum grain = sprout"⟩,
  ⟨⟨"enum pebble = chip",⟨"entry.yu",3,46,64⟩⟩,0,"enum pebble = chip"⟩,
  ⟨⟨"enum cobalt = blue",⟨"entry.yu",4,66,84⟩⟩,0,"enum cobalt = blue"⟩,
  ⟨⟨"enum ochre = gold",⟨"entry.yu",5,86,103⟩⟩,0,"enum ochre = gold"⟩,
  ⟨⟨"role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"",⟨"entry.yu",6,105,200⟩⟩,0,"role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\""⟩,
  ⟨⟨"role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"",⟨"entry.yu",7,202,308⟩⟩,0,"role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\""⟩,
  ⟨⟨"role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out",⟨"entry.yu",8,310,379⟩⟩,0,"role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out"⟩,
  ⟨⟨"impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"",⟨"entry.yu",9,381,444⟩⟩,0,"impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\""⟩,
  ⟨⟨"impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"",⟨"entry.yu",10,446,509⟩⟩,0,"impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\""⟩,
  ⟨⟨"impl Settle grain",⟨"entry.yu",11,511,528⟩⟩,0,"impl Settle grain"⟩,
  ⟨⟨"impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue",⟨"entry.yu",12,530,696⟩⟩,0,"impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue"⟩,
  ⟨⟨"role Render 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",13,698,744⟩⟩,0,"role Render 'x 'y:\n    our x.render: 'y -> str"⟩,
  ⟨⟨"role AuditOne 'x:\n    our x.audit: () -> str",⟨"entry.yu",14,746,790⟩⟩,0,"role AuditOne 'x:\n    our x.audit: () -> str"⟩,
  ⟨⟨"role AuditPair 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",15,792,841⟩⟩,0,"role AuditPair 'x 'y:\n    our x.render: 'y -> str"⟩,
  ⟨⟨"role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"",⟨"entry.yu",16,843,925⟩⟩,0,"role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\""⟩,
  ⟨⟨"role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"",⟨"entry.yu",17,927,1013⟩⟩,0,"role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\""⟩,
  ⟨⟨"role Unrelated 'x 'y:\n    our x.alternate: 'y -> str",⟨"entry.yu",18,1015,1067⟩⟩,0,"role Unrelated 'x 'y:\n    our x.alternate: 'y -> str"⟩,
  ⟨⟨"our impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"",⟨"winner.yu",0,0,71⟩⟩,4,"impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\""⟩,
  ⟨⟨"my impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"",⟨"spare.yu",0,0,57⟩⟩,3,"impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\""⟩,
  ⟨⟨"my impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"",⟨"spare.yu",1,59,152⟩⟩,3,"impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\""⟩,
  ⟨⟨"my wind(v: cobalt) = {again: wind v}",⟨"entry.yu",19,1069,1105⟩⟩,0,"my wind(v: cobalt) = {again: wind v}"⟩,
  ⟨⟨"my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)",⟨"entry.yu",20,1107,1202⟩⟩,0,"my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)"⟩]

private theorem root_literal651 (b : Block)
    (a : b.text.startsWith "our impl " = false)
    (c : b.text.startsWith "pub impl " = false)
    (m : b.text.startsWith "my impl " = false) :
    rootSourceBlock b = PackedBlock.literal b := by
  unfold rootSourceBlock readImplIntro
  simp only [a,c,m,Bool.false_eq_true,ite_false]
  split <;> rfl

private theorem audit_root_as_literals651 :
    auditScope.rootDecls.map rootSourceBlock = auditRootDecls651.map PackedBlock.literal := by
  have roots : auditScope.rootDecls = auditRootDecls651 := rfl
  rw [roots]
  apply List.map_congr_left
  intro b hb
  simp only [auditRootDecls651,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact root_literal651 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem audit_prefix651 : ScopedPrefix auditScope = auditRootDecls651.map PackedBlock.literal := by
  change (auditScope.rootDecls.map rootSourceBlock).takeWhile (fun b => b.text.startsWith "struct ") ++
    [] ++ (auditScope.rootDecls.map rootSourceBlock).drop
      ((auditScope.rootDecls.map rootSourceBlock).takeWhile (fun b => b.text.startsWith "struct ")).length = _
  rw [audit_root_as_literals651]
  have notStruct : "enum grain = sprout".startsWith "struct " = false := by decide +kernel
  have noUpper : (auditRootDecls651.map PackedBlock.literal).takeWhile
      (fun b => b.text.startsWith "struct ") = [] := by
    unfold auditRootDecls651 PackedBlock.literal
    simp only [List.map_cons,List.takeWhile_cons,notStruct,Bool.false_eq_true,ite_false]
  rw [noUpper]
  rfl

theorem audit_static_blocks651 : auditPack651.staticBlocks = auditStaticBlocks651 := by
  change ScopedPrefix auditScope ++ auditScope.childImpls.map ImplSlice.packed ++ ScopedSuffix auditScope = _
  rw [audit_prefix651]
  rfl

def auditRoleBlocks651 : List PackedBlock := [
  ⟨⟨"role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"",⟨"entry.yu",6,105,200⟩⟩,0,"role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\""⟩,
  ⟨⟨"role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"",⟨"entry.yu",7,202,308⟩⟩,0,"role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\""⟩,
  ⟨⟨"role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out",⟨"entry.yu",8,310,379⟩⟩,0,"role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out"⟩,
  ⟨⟨"role Render 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",13,698,744⟩⟩,0,"role Render 'x 'y:\n    our x.render: 'y -> str"⟩,
  ⟨⟨"role AuditOne 'x:\n    our x.audit: () -> str",⟨"entry.yu",14,746,790⟩⟩,0,"role AuditOne 'x:\n    our x.audit: () -> str"⟩,
  ⟨⟨"role AuditPair 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",15,792,841⟩⟩,0,"role AuditPair 'x 'y:\n    our x.render: 'y -> str"⟩,
  ⟨⟨"role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"",⟨"entry.yu",16,843,925⟩⟩,0,"role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\""⟩,
  ⟨⟨"role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"",⟨"entry.yu",17,927,1013⟩⟩,0,"role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\""⟩,
  ⟨⟨"role Unrelated 'x 'y:\n    our x.alternate: 'y -> str",⟨"entry.yu",18,1015,1067⟩⟩,0,"role Unrelated 'x 'y:\n    our x.alternate: 'y -> str"⟩]

theorem audit_role_filter651 : (auditPack651.staticBlocks.filter (·.text.startsWith "role ")) = auditRoleBlocks651 := by
  rw [audit_static_blocks651]
  have u0 : "enum grain = sprout".startsWith "role " = false := by decide +kernel
  have u1 : "enum pebble = chip".startsWith "role " = false := by decide +kernel
  have u2 : "enum cobalt = blue".startsWith "role " = false := by decide +kernel
  have u3 : "enum ochre = gold".startsWith "role " = false := by decide +kernel
  have u4 : "role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"".startsWith "role " = true := by decide +kernel
  have u5 : "role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"".startsWith "role " = true := by decide +kernel
  have u6 : "role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out".startsWith "role " = true := by decide +kernel
  have u7 : "impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"".startsWith "role " = false := by decide +kernel
  have u8 : "impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"".startsWith "role " = false := by decide +kernel
  have u9 : "impl Settle grain".startsWith "role " = false := by decide +kernel
  have u10 : "impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue".startsWith "role " = false := by decide +kernel
  have u11 : "role Render 'x 'y:\n    our x.render: 'y -> str".startsWith "role " = true := by decide +kernel
  have u12 : "role AuditOne 'x:\n    our x.audit: () -> str".startsWith "role " = true := by decide +kernel
  have u13 : "role AuditPair 'x 'y:\n    our x.render: 'y -> str".startsWith "role " = true := by decide +kernel
  have u14 : "role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"".startsWith "role " = true := by decide +kernel
  have u15 : "role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"".startsWith "role " = true := by decide +kernel
  have u16 : "role Unrelated 'x 'y:\n    our x.alternate: 'y -> str".startsWith "role " = true := by decide +kernel
  have u17 : "impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"".startsWith "role " = false := by decide +kernel
  have u18 : "impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"".startsWith "role " = false := by decide +kernel
  have u19 : "impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"".startsWith "role " = false := by decide +kernel
  have u20 : "my wind(v: cobalt) = {again: wind v}".startsWith "role " = false := by decide +kernel
  have u21 : "my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)".startsWith "role " = false := by decide +kernel
  unfold auditStaticBlocks651 auditRoleBlocks651
  simp only [List.filter_cons,List.filter_nil,Bool.false_eq_true,ite_true,ite_false,
    u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20,u21]

def auditImplBlocks651 : List PackedBlock := [
  ⟨⟨"impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"",⟨"entry.yu",9,381,444⟩⟩,0,"impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\""⟩,
  ⟨⟨"impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"",⟨"entry.yu",10,446,509⟩⟩,0,"impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\""⟩,
  ⟨⟨"impl Settle grain",⟨"entry.yu",11,511,528⟩⟩,0,"impl Settle grain"⟩,
  ⟨⟨"impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue",⟨"entry.yu",12,530,696⟩⟩,0,"impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue"⟩,
  ⟨⟨"our impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"",⟨"winner.yu",0,0,71⟩⟩,4,"impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\""⟩,
  ⟨⟨"my impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"",⟨"spare.yu",0,0,57⟩⟩,3,"impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\""⟩,
  ⟨⟨"my impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"",⟨"spare.yu",1,59,152⟩⟩,3,"impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\""⟩]

theorem audit_impl_filter651 : (auditPack651.staticBlocks.filter (·.text.startsWith "impl ")) = auditImplBlocks651 := by
  rw [audit_static_blocks651]
  have u0 : "enum grain = sprout".startsWith "impl " = false := by decide +kernel
  have u1 : "enum pebble = chip".startsWith "impl " = false := by decide +kernel
  have u2 : "enum cobalt = blue".startsWith "impl " = false := by decide +kernel
  have u3 : "enum ochre = gold".startsWith "impl " = false := by decide +kernel
  have u4 : "role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"".startsWith "impl " = false := by decide +kernel
  have u5 : "role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"".startsWith "impl " = false := by decide +kernel
  have u6 : "role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out".startsWith "impl " = false := by decide +kernel
  have u7 : "impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"".startsWith "impl " = true := by decide +kernel
  have u8 : "impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"".startsWith "impl " = true := by decide +kernel
  have u9 : "impl Settle grain".startsWith "impl " = true := by decide +kernel
  have u10 : "impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue".startsWith "impl " = true := by decide +kernel
  have u11 : "role Render 'x 'y:\n    our x.render: 'y -> str".startsWith "impl " = false := by decide +kernel
  have u12 : "role AuditOne 'x:\n    our x.audit: () -> str".startsWith "impl " = false := by decide +kernel
  have u13 : "role AuditPair 'x 'y:\n    our x.render: 'y -> str".startsWith "impl " = false := by decide +kernel
  have u14 : "role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"".startsWith "impl " = false := by decide +kernel
  have u15 : "role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"".startsWith "impl " = false := by decide +kernel
  have u16 : "role Unrelated 'x 'y:\n    our x.alternate: 'y -> str".startsWith "impl " = false := by decide +kernel
  have u17 : "impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"".startsWith "impl " = true := by decide +kernel
  have u18 : "impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"".startsWith "impl " = true := by decide +kernel
  have u19 : "impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"".startsWith "impl " = true := by decide +kernel
  have u20 : "my wind(v: cobalt) = {again: wind v}".startsWith "impl " = false := by decide +kernel
  have u21 : "my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)".startsWith "impl " = false := by decide +kernel
  unfold auditStaticBlocks651 auditImplBlocks651
  simp only [List.filter_cons,List.filter_nil,Bool.false_eq_true,ite_true,ite_false,
    u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20,u21]


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
