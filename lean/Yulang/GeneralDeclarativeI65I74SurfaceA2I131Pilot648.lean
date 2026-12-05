import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Loader648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

inductive IntroVis where
  | entryLocal
  | my
  | our
  | pub
  deriving DecidableEq, Repr

structure ImplSlice where
  introVis : IntroVis
  spelling : String
  skip : Nat
  block : Block
  deriving DecidableEq, Repr

/-- A scoped lexical intro reader. Actual impl syntax is checked by the
legacy canonical decoder after scope selection, not by this reader. -/
def readImplIntro (b : Block) : Option ImplSlice :=
  if b.text.startsWith "our impl " then
    (unframe b.text "our " "").map fun s => ⟨.our,s,4,b⟩
  else if b.text.startsWith "pub impl " then
    (unframe b.text "pub " "").map fun s => ⟨.pub,s,4,b⟩
  else if b.text.startsWith "my impl " then
    (unframe b.text "my " "").map fun s => ⟨.my,s,3,b⟩
  else if b.text.startsWith "impl " then some ⟨.entryLocal,b.text,0,b⟩
  else none

/-- For this pilot, a call is in the entry module; a direct child is a
different module in the same band. There is no cross-band candidate. -/
def viewedFromEntry (impl : ImplSlice) : Bool :=
  match impl.introVis with
  | .our | .pub => true
  | _ => false

structure PackedBlock where
  original : Block
  dropBytes : Nat
  text : String
  deriving DecidableEq, Repr

def PackedBlock.literal (b : Block) : PackedBlock := ⟨b,0,b.text⟩

def ImplSlice.packed (i : ImplSlice) : PackedBlock := ⟨i.block,i.skip,i.spelling⟩

structure PackedEntry where
  blocks : List PackedBlock
  staticBlocks : List PackedBlock
  visibleImpls : List FileSite
  bindings : List (String × FileSite)
  call : FileSite

def PackedEntry.emit (p : PackedEntry) : String :=
  String.intercalate "\n\n" (p.blocks.map (·.text)) ++ "\n"

private def readExportEnum (b : Block) : Option (String × PackedBlock) := do
  let text ← unframe b.text "pub " ""
  let .enum n _ ← parseDecl629 text | none
  return (n,⟨b,4,text⟩)

private def takeExport (c : DirectChild) (b : Block) :
    Option ((String × String) × PackedBlock) :=
  (readExportEnum b).map fun (n,s) => ((c.name,n),s)

private def namesInCode (s : String) : List String :=
  let pattern := s.toList.foldl (fun (st : Bool × List Char) c =>
    if c = '"' then (!st.1,' ' :: st.2)
    else if st.1 || !(c.isAlphanum || c = '_') then (st.1,' ' :: st.2)
    else (st.1,c :: st.2)) (false,[])
  splitAll (String.ofList pattern.2.reverse) " "

private def anyImportedNameInChildImpl (xs : List String) (i : ImplSlice) : Bool :=
  (namesInCode i.spelling).any (fun n => xs.contains n)

private def declaredName (block : String) : Option String :=
  match (namesInCode block).filter (!·.isEmpty) with
  | k :: n :: _ =>
    if ["role","enum","struct","my"].contains k then some n else none
  | _ => none

structure ScopeRows where
  rootDecls : List Block
  recur : Block
  calls : Block
  producerText : String
  callText : String
  childExports : List ((String × String) × PackedBlock)
  childImpls : List ImplSlice

private def allExports (children : List DirectChild) :
    Option (List ((String × String) × PackedBlock)) :=
  (children.mapM fun (c : DirectChild) => (c.blocks.filter (·.text.startsWith "pub enum ")).mapM (takeExport c)).map List.flatten

private def implInputs (children : List DirectChild) : List Block :=
  (children.flatMap (·.blocks)).filter (fun b => !b.text.startsWith "pub enum ")

private def scopeRows (r : ReadEntry) : Option ScopeRows := do
  let calls :: recur :: revDecls := r.core.reverse | none
  let [pd,co] := splitAll calls.text "\n" | none
  let exports ← allExports r.children
  let childImpls ← (implInputs r.children).mapM readImplIntro
  return ⟨revDecls.reverse,recur,calls,pd,co,exports,childImpls⟩

def ScopeRows.importedNames (s : ScopeRows) : List String := s.childExports.map (·.1.2)

private def scopedGuards (r : ReadEntry) (q : OriginalOccurrence) (s : ScopeRows) : Bool :=
  !s.producerText.isEmpty && !s.callText.isEmpty && q.path == r.file.path &&
  q.row == s.calls.origin.row+1 &&
  decide s.importedNames.Nodup && decide r.nameUses.Nodup &&
  s.childExports.all (fun x => r.nameUses.contains x.1) &&
  r.nameUses.all (fun u => s.childExports.any (·.1 == u)) &&
  !(s.rootDecls ++ [s.recur,s.calls]).any (fun b =>
    (declaredName b.text).elim false (fun n => s.importedNames.contains n)) &&
  !(declaredName s.callText).elim false (fun n => s.importedNames.contains n) &&
  !s.childImpls.any (fun i => i.introVis == .entryLocal ||
    anyImportedNameInChildImpl s.importedNames i)

def rootSourceBlock (b : Block) : PackedBlock :=
  (readImplIntro b).elim (PackedBlock.literal b) ImplSlice.packed

def ScopedPrefix (s : ScopeRows) : List PackedBlock :=
  let rootDecls := s.rootDecls.map rootSourceBlock
  let prefixUpper := rootDecls.takeWhile (fun b => b.text.startsWith "struct ")
  prefixUpper ++ s.childExports.map (·.2) ++ rootDecls.drop prefixUpper.length

def ScopedSuffix (s : ScopeRows) : List PackedBlock :=
  [PackedBlock.literal s.recur,PackedBlock.literal s.calls]

def ScopedCall (q : OriginalOccurrence) (s : ScopeRows) : FileSite :=
  ⟨q.path,q.row,s.calls.origin.lo+s.producerText.utf8ByteSize+1,s.calls.origin.hi⟩

/-- Entry layout pilot: explicitly imported public single-tag enums may
come from loaded children. Imported names are unique and may be used in
the entry's original code; child impls still use entry-declared names
only. Upper companion syntax stays in its original prefix. -/
def packEntry (r : ReadEntry) (q : OriginalOccurrence) : Option PackedEntry := do
  let s ← scopeRows r
  if scopedGuards r q s then
    let visible := s.childImpls.filter viewedFromEntry
    return ⟨ScopedPrefix s ++ visible.map ImplSlice.packed ++ ScopedSuffix s,
      ScopedPrefix s ++ s.childImpls.map ImplSlice.packed ++ ScopedSuffix s,
      (s.rootDecls.filterMap readImplIntro).map (·.block.origin) ++ visible.map (·.block.origin),
      s.childExports.map (fun (k,b) => (k.2,b.original.origin)), ScopedCall q s⟩
  else none

/-- Lexical written impl wrapper. Prefixes outside this small source
grammar are not classified by this relation. -/
def IntroWritten (b : Block) (i : ImplSlice) : Prop :=
  i.block = b ∧ match i.introVis with
  | .our => b.text.startsWith "our impl " = true ∧
    unframe b.text "our " "" = some i.spelling ∧ i.skip = 4
  | .pub => b.text.startsWith "our impl " = false ∧ b.text.startsWith "pub impl " = true ∧
    unframe b.text "pub " "" = some i.spelling ∧ i.skip = 4
  | .my => b.text.startsWith "our impl " = false ∧ b.text.startsWith "pub impl " = false ∧
    b.text.startsWith "my impl " = true ∧ unframe b.text "my " "" = some i.spelling ∧ i.skip = 3
  | .entryLocal => b.text.startsWith "our impl " = false ∧ b.text.startsWith "pub impl " = false ∧
    b.text.startsWith "my impl " = false ∧ b.text.startsWith "impl " = true ∧
    i.spelling = b.text ∧ i.skip = 0

theorem intro_exact (b : Block) (i : ImplSlice) :
    readImplIntro b = some i ↔ IntroWritten b i := by
  rcases i with ⟨v,sp,k,src⟩
  by_cases a : b.text.startsWith "our impl " = true <;>
    by_cases u : b.text.startsWith "pub impl " = true <;>
    by_cases m : b.text.startsWith "my impl " = true <;>
    by_cases d : b.text.startsWith "impl " = true <;>
    cases v <;> simp [readImplIntro,IntroWritten,a,u,m,d] <;> grind

/-- An explicit import has a concrete defining child file, name, enum
declaration and original packed-block origin; no import result is supplied. -/
def ChildExportWritten (c : DirectChild) (b : Block)
    (e : (String × String) × PackedBlock) : Prop :=
  ∃ text n tag, unframe b.text "pub " "" = some text ∧
    parseDecl629 text = some (.enum n tag) ∧
    e.1 = (c.name,n) ∧ e.2 = ⟨b,4,text⟩

theorem child_export_exact (c : DirectChild) (b : Block)
    (e : (String × String) × PackedBlock) :
    takeExport c b = some e ↔ ChildExportWritten c b e := by
  unfold takeExport ChildExportWritten
  constructor
  · intro h
    obtain ⟨⟨name,block⟩,o,eq⟩ := Option.map_eq_some_iff.mp h
    unfold readExportEnum at o
    obtain ⟨txt,fr,o⟩ := Option.bind_eq_some_iff.mp o
    obtain ⟨d,rd,o⟩ := Option.bind_eq_some_iff.mp o
    cases d <;> simp_all
    exact ⟨congrArg Prod.fst eq.symm,congrArg Prod.snd eq.symm⟩
  · rintro ⟨txt,n,t,fr,rd,nm,blk⟩
    apply Option.map_eq_some_iff.mpr
    refine ⟨(n,⟨b,4,txt⟩),?_,?_⟩
    · simp only [readExportEnum,Option.bind_eq_bind,fr,rd,Option.bind_some]
      rfl
    · exact Prod.ext nm.symm blk.symm

def ChildExportsWritten (c : DirectChild) (xs : List ((String × String) × PackedBlock)) : Prop :=
  Corresponds (ChildExportWritten c) (c.blocks.filter (·.text.startsWith "pub enum ")) xs

def AllExportsWritten (children : List DirectChild)
    (exports : List ((String × String) × PackedBlock)) : Prop :=
  ∃ lists, Corresponds ChildExportsWritten children lists ∧ exports = lists.flatten

theorem all_exports_exact (children : List DirectChild)
    (exports : List ((String × String) × PackedBlock)) :
    allExports children = some exports ↔ AllExportsWritten children exports := by
  have child (c : DirectChild) (xs : List ((String × String) × PackedBlock)) :
      (c.blocks.filter (·.text.startsWith "pub enum ")).mapM (takeExport c) = some xs ↔
        ChildExportsWritten c xs := map_read_exact _ _ (child_export_exact c) _ _
  simp only [allExports,AllExportsWritten,Option.map_eq_some_iff]
  constructor
  · rintro ⟨xs,h,eq⟩
    exact ⟨xs,(map_read_exact _ _ child _ _).mp h,eq.symm⟩
  · rintro ⟨xs,h,eq⟩
    exact ⟨xs,(map_read_exact _ _ child _ _).mpr h,eq.symm⟩

/-- Source rows cut from the terminal call block of the original entry.
Every written child export and impl is listed once, in source order. -/
def ScopeRowsWritten (r : ReadEntry) (s : ScopeRows) : Prop :=
  r.core = s.rootDecls ++ [s.recur,s.calls] ∧
  splitAll s.calls.text "\n" = [s.producerText,s.callText] ∧
  AllExportsWritten r.children s.childExports ∧
  Corresponds IntroWritten (implInputs r.children) s.childImpls

theorem scope_rows_exact (r : ReadEntry) (s : ScopeRows) :
    scopeRows r = some s ↔ ScopeRowsWritten r s := by
  unfold scopeRows ScopeRowsWritten
  constructor
  · intro h
    split at h
    next c re rev core =>
      split at h
      next pd co calls =>
        obtain ⟨exports,e,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨impls,im,h⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj h
        have eq := congrArg List.reverse core
        simp at eq
        exact ⟨eq,calls,(all_exports_exact _ _).mp e,
          (map_read_exact _ _ intro_exact _ _).mp im⟩
      · contradiction
    · contradiction
  · rintro ⟨c,l,e,i⟩
    have rev : r.core.reverse = s.calls :: s.recur :: s.rootDecls.reverse := by
      rw [c]
      simp
    have er := (all_exports_exact _ _).mpr e
    have ir := (map_read_exact _ _ intro_exact _ _).mpr i
    simp only [rev,l,Option.bind_eq_bind,er,ir,Option.bind_some,List.reverse_reverse]
    cases s
    rfl

/-- An ordered correspondence does not introduce any synthetic right
element: it is paired with an actual element of the authored list. -/
theorem correspondence_mem_right {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Corresponds R xs ys) {y : β} (m : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Corresponds] at h m
  | cons x xs ih =>
    cases ys with
    | nil => simp at m
    | cons z zs =>
      have both : R x z ∧ Corresponds R xs zs := h
      rcases List.mem_cons.mp m with rfl|tail
      · exact ⟨x,List.mem_cons_self,both.1⟩
      · obtain ⟨v,a,b⟩ := ih both.2 tail
        exact ⟨v,List.mem_cons_of_mem x a,b⟩

theorem scoped_impl_original {e : ReadEntry} {s : ScopeRows}
    (rows : ScopeRowsWritten e s) {i : ImplSlice} (m : i ∈ s.childImpls) :
    ∃ child ∈ e.children, i.block ∈ child.blocks ∧ IntroWritten i.block i := by
  obtain ⟨b,h,exactB⟩ := correspondence_mem_right rows.2.2.2 m
  have h' : b ∈ e.children.flatMap DirectChild.blocks := (List.mem_filter.mp h).1
  obtain ⟨c,mem,block⟩ := List.mem_flatMap.mp h'
  exact ⟨c,mem,exactB.1 ▸ block,exactB.1 ▸ exactB⟩

theorem scoped_enum_original {e : ReadEntry} {s : ScopeRows}
    (rows : ScopeRowsWritten e s) {entry : (String × String) × PackedBlock}
    (m : entry ∈ s.childExports) :
    ∃ child ∈ e.children, ∃ b ∈ child.blocks, ChildExportWritten child b entry := by
  obtain ⟨lists,h,eq⟩ := rows.2.2.1
  rw [eq] at m
  obtain ⟨xs,more,inXS⟩ := List.mem_flatten.mp m
  obtain ⟨c,inC,fromC⟩ := correspondence_mem_right h more
  obtain ⟨b,inB,exp⟩ := correspondence_mem_right fromC inXS
  exact ⟨c,inC,b,(List.mem_filter.mp inB).1,exp⟩

/-- The same actual root's authored loading and visibility restrict the
projected rows. Nothing in ScopeRows or these conditions is an election,
K2 verdict, candidate value or solver model. -/
def ScopeConditions (r : ReadEntry) (q : OriginalOccurrence) (s : ScopeRows) : Prop :=
  s.producerText.isEmpty = false ∧ s.callText.isEmpty = false ∧
  q.path = r.file.path ∧ q.row = s.calls.origin.row+1 ∧
  s.importedNames.Nodup ∧ r.nameUses.Nodup ∧
  (∀ x ∈ s.childExports, x.1 ∈ r.nameUses) ∧
  (∀ u ∈ r.nameUses, ∃ x ∈ s.childExports, x.1 = u) ∧
  (∀ b ∈ s.rootDecls ++ [s.recur,s.calls],
      (declaredName b.text).elim false (fun n => s.importedNames.contains n) = false) ∧
  (declaredName s.callText).elim false (fun n => s.importedNames.contains n) = false ∧
  (∀ i ∈ s.childImpls, i.introVis ≠ .entryLocal ∧
    anyImportedNameInChildImpl s.importedNames i = false)

theorem scope_guards_exact (r : ReadEntry) (q : OriginalOccurrence) (s : ScopeRows) :
    scopedGuards r q s = true ↔ ScopeConditions r q s := by
  simp [scopedGuards,ScopeConditions,and_assoc,or_imp,forall_and]

/-- For the actual direct child, only our/pub declarations enter the
root's projected candidate bytes. Access classification is not a head match. -/
theorem viewed_from_entry_exact (i : ImplSlice) :
    viewedFromEntry i = true ↔ i.introVis = .our ∨ i.introVis = .pub := by
  cases h : i.introVis <;> simp [viewedFromEntry,h]

/-- Source-level projection of exactly the visible declaration blocks.
The all-rows view checks loaded-but-private declarations statically. -/
def PackedWritten (r : ReadEntry) (q : OriginalOccurrence) (p : PackedEntry) : Prop :=
  ∃ s, ScopeRowsWritten r s ∧ ScopeConditions r q s ∧
    let visible := s.childImpls.filter viewedFromEntry
    p.blocks = ScopedPrefix s ++ visible.map ImplSlice.packed ++ ScopedSuffix s ∧
    p.staticBlocks = ScopedPrefix s ++ s.childImpls.map ImplSlice.packed ++ ScopedSuffix s ∧
    p.visibleImpls = (s.rootDecls.filterMap readImplIntro).map (·.block.origin) ++ visible.map (·.block.origin) ∧
    p.bindings = s.childExports.map (fun (k,b) => (k.2,b.original.origin)) ∧
    p.call = ScopedCall q s

theorem pack_entry_exact (r : ReadEntry) (q : OriginalOccurrence) (p : PackedEntry) :
    packEntry r q = some p ↔ PackedWritten r q p := by
  unfold packEntry PackedWritten
  constructor
  · intro h
    obtain ⟨s,src,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next guards =>
      cases Option.some.inj h
      exact ⟨s,(scope_rows_exact _ _).mp src,(scope_guards_exact _ _ _).mp guards,rfl,rfl,rfl,rfl,rfl⟩
    · contradiction
  · rintro ⟨s,src,h,bs,sts,vs,ks,cs⟩
    have src' := (scope_rows_exact _ _).mpr src
    have h' := (scope_guards_exact _ _ _).mpr h
    simp only [Option.bind_eq_bind,src',Option.bind_some,h',ite_true]
    congr 1
    rcases p with ⟨a,b,c,d,e⟩
    simp only at bs sts vs ks cs
    simp only [bs,sts,vs,ks,cs]

private def staticEnvelope (p : PackedEntry) : Bool :=
  let bytes := (String.intercalate "\n\n" (p.staticBlocks.map (·.text)) ++ "\n").toUTF8
  let f := match readUpperDoc bytes with
    | some upper => decodeTrial upper.preludeOnlyText.toUTF8
    | none => decodeTrial bytes
  f.isSome && (f.map checkStaticDecls).getD false

private def originalRow? (p : PackedEntry) (row : Nat) : Option FileSite :=
  p.blocks[row]?.map (·.original.origin)

private def bringSite (files : List OriginalFile) (packed : String) (base : Nat)
    (span : Site) (b : PackedBlock) : Option FileSite := do
  if span.lo < base || span.lo ≥ span.hi || span.hi > base+b.text.utf8ByteSize then none else
    let old := b.original.origin
    let lo := old.lo+b.dropBytes+(span.lo-base)
    let hi := old.lo+b.dropBytes+(span.hi-base)
    let [f] := files.filter (fun f => f.path == old.path) | none
    if hi ≤ old.hi && hi ≤ f.bytes.size &&
        decide (f.bytes.extract lo hi = packed.toUTF8.extract span.lo span.hi) then
      some ⟨old.path,old.row,lo,hi⟩ else none

private def relocateAux (files : List OriginalFile) (packed : String) (span : Site) :
    List PackedBlock → Nat → Option FileSite
  | [], _ => none
  | b :: bs, base =>
    if span.lo < base+b.text.utf8ByteSize then bringSite files packed base span b else
      relocateAux files packed span bs (base+b.text.utf8ByteSize+2)

/-- Translate a real internal span to the exact corresponding original
file bytes, verifying the slice, not only the identifier or ordinal. -/
def relocate (files : List OriginalFile) (p : PackedEntry) (span : Site) : Option FileSite := do
  let s ← relocateAux files p.emit span p.blocks 0
  if s.path == p.call.path && p.call.lo ≤ s.lo && s.hi ≤ p.call.hi then
    return {s with row := p.call.row}
  else return s

/-- Original-window obligation. The expected token is still separately
tied to its declaration; equality here is stronger than a name match. -/
def WindowInOriginal (files : List OriginalFile) (expected : ByteArray)
    (s : FileSite) : Prop :=
  ∃ f, files.filter (fun file => file.path == s.path) = [f] ∧
    s.lo < s.hi ∧ s.hi ≤ f.bytes.size ∧
    f.bytes.extract s.lo s.hi = expected

private theorem bring_site_authentic {files : List OriginalFile} {packed : String} {base : Nat}
    {span : Site} {b : PackedBlock} {s : FileSite}
    (h : bringSite files packed base span b = some s) :
    s.path = b.original.origin.path ∧ s.row = b.original.origin.row ∧
      s.lo = b.original.origin.lo+b.dropBytes+(span.lo-base) ∧
      s.hi = b.original.origin.lo+b.dropBytes+(span.hi-base) ∧
      WindowInOriginal files (packed.toUTF8.extract span.lo span.hi) s := by
  unfold bringSite at h
  split at h
  · contradiction
  next bounds =>
    dsimp only at h
    split at h
    next file pick =>
      split at h
      next eq =>
        cases Option.some.inj h
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at bounds
        simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
        constructor
        · rfl
        constructor
        · rfl
        refine ⟨rfl,rfl,⟨file,pick,?_,eq.1.2,eq.2⟩⟩
        change b.original.origin.lo+b.dropBytes+(span.lo-base) <
          b.original.origin.lo+b.dropBytes+(span.hi-base)
        omega
      · contradiction
    · contradiction

private theorem relocate_aux_authentic {files : List OriginalFile} {packed : String}
    {span : Site} {s : FileSite} (bs : List PackedBlock) (base : Nat)
    (h : relocateAux files packed span bs base = some s) :
    ∃ b ∈ bs, s.path = b.original.origin.path ∧
      WindowInOriginal files (packed.toUTF8.extract span.lo span.hi) s := by
  induction bs generalizing base with
  | nil => simp [relocateAux] at h
  | cons b bs ih =>
    unfold relocateAux at h
    split at h
    · have hit := bring_site_authentic h
      exact ⟨b,List.mem_cons_self,hit.1,hit.2.2.2.2⟩
    · obtain ⟨c,mem,path,win⟩ := ih _ h
      exact ⟨c,List.mem_cons_of_mem b mem,path,win⟩

/-- A successful relocation certifies actual original bytes and the
specific mapped declaration block, including across different files. -/
theorem relocate_authentic {files : List OriginalFile} {p : PackedEntry}
    {span : Site} {s : FileSite} (h : relocate files p span = some s) :
    ∃ b ∈ p.blocks, s.path = b.original.origin.path ∧
      WindowInOriginal files (p.emit.toUTF8.extract span.lo span.hi) s := by
  unfold relocate at h
  obtain ⟨r,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,mem,path,win⟩ := relocate_aux_authentic p.blocks 0 read
  split at h
  · cases Option.some.inj h
    exact ⟨b,mem,path,win⟩
  · cases Option.some.inj h
    exact ⟨b,mem,path,win⟩

/-- Relation to a single actual block: select an internal subwindow,
restore the original prefix length and file identity, and check bytes. -/
def BlockWindowWritten (files : List OriginalFile) (packed : String) (span : Site)
    (b : PackedBlock) (base : Nat) (s : FileSite) : Prop :=
  base ≤ span.lo ∧ span.lo < span.hi ∧ span.hi ≤ base+b.text.utf8ByteSize ∧
  s = ⟨b.original.origin.path,b.original.origin.row,
    b.original.origin.lo+b.dropBytes+(span.lo-base),
    b.original.origin.lo+b.dropBytes+(span.hi-base)⟩ ∧
  s.hi ≤ b.original.origin.hi ∧
  WindowInOriginal files (packed.toUTF8.extract span.lo span.hi) s

theorem block_window_exact (files : List OriginalFile) (packed : String) (span : Site)
    (b : PackedBlock) (base : Nat) (s : FileSite) :
    bringSite files packed base span b = some s ↔ BlockWindowWritten files packed span b base s := by
  unfold bringSite BlockWindowWritten
  constructor
  · intro h
    split at h
    · contradiction
    next limits =>
      dsimp only at h
      split at h
      next file pick =>
        split at h
        next ok =>
          cases Option.some.inj h
          simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_lt,Nat.not_le] at limits
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          refine ⟨limits.1.1,limits.1.2,limits.2,rfl,ok.1.1,⟨file,pick,?_,ok.1.2,ok.2⟩⟩
          change b.original.origin.lo+b.dropBytes+(span.lo-base) <
            b.original.origin.lo+b.dropBytes+(span.hi-base)
          omega
        · contradiction
      · contradiction
  · rintro ⟨lo,ord,hi,rfl,be,⟨f,one,_,lim,bytes⟩⟩
    simp only at one lim bytes be
    simp only [Nat.not_lt.mpr lo, Nat.not_le.mpr ord, Nat.not_lt.mpr hi,
      decide_false,Bool.false_or, Bool.false_eq_true,ite_false,one,be,lim,bytes,
      decide_true,Bool.true_and,ite_true]

/-- Specification of the first block containing the internal window,
using ordered blocks and byte lengths rather than the relocating reader. -/
def PackedWindowWritten (files : List OriginalFile) (packed : String) (span : Site) :
    List PackedBlock → Nat → FileSite → Prop
  | [], _, _ => False
  | b :: bs, base, s =>
    BlockWindowWritten files packed span b base s ∨
      (base+b.text.utf8ByteSize ≤ span.lo ∧
       PackedWindowWritten files packed span bs (base+b.text.utf8ByteSize+2) s)

theorem packed_window_exact (files : List OriginalFile) (packed : String) (span : Site)
    (bs : List PackedBlock) (base : Nat) (s : FileSite) :
    relocateAux files packed span bs base = some s ↔
      PackedWindowWritten files packed span bs base s := by
  induction bs generalizing base with
  | nil => simp [relocateAux,PackedWindowWritten]
  | cons b bs ih =>
    unfold relocateAux PackedWindowWritten
    split
    next inside =>
      rw [block_window_exact]
      simp [Nat.not_le.mpr inside]
    next outside =>
      rw [ih]
      have miss : ¬BlockWindowWritten files packed span b base s := by
        intro h
        exact outside (Nat.lt_of_lt_of_le h.2.1 h.2.2.1)
      simp [miss,Nat.le_of_not_gt outside]

def OriginalSiteWritten (files : List OriginalFile) (p : PackedEntry) (span : Site)
    (s : FileSite) : Prop :=
  ∃ a, PackedWindowWritten files p.emit span p.blocks 0 a ∧
    ((a.path = p.call.path ∧ p.call.lo ≤ a.lo ∧ a.hi ≤ p.call.hi) ∧
      s = {a with row := p.call.row} ∨
      ¬(a.path = p.call.path ∧ p.call.lo ≤ a.lo ∧ a.hi ≤ p.call.hi) ∧ s = a)

/-- Both directions of the file-qualified subwindow recovery, with the
consumer row rebased separately from its textual block's producer row. -/
theorem original_site_exact (files : List OriginalFile) (p : PackedEntry) (span : Site)
    (s : FileSite) : relocate files p span = some s ↔ OriginalSiteWritten files p span s := by
  unfold relocate OriginalSiteWritten
  constructor
  · intro h
    obtain ⟨a,read,h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨a,(packed_window_exact _ _ _ _ _ _).mp read,?_⟩
    split at h
    next yes =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
      exact Or.inl ⟨⟨yes.1.1,yes.1.2,yes.2⟩,(Option.some.inj h).symm⟩
    next no =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at no
      exact Or.inr ⟨fun z => no ⟨⟨z.1,z.2.1⟩,z.2.2⟩,(Option.some.inj h).symm⟩
  · rintro ⟨a,read,yes|no⟩
    · obtain ⟨⟨id,lo,hi⟩,rfl⟩ := yes
      simp [Option.bind_eq_bind,(packed_window_exact _ _ _ _ _ _).mpr read,id,lo,hi]
    · obtain ⟨bad,rfl⟩ := no
      simp [Option.bind_eq_bind,(packed_window_exact _ _ _ _ _ _).mpr read,and_assoc,bad]

structure SeatOrigin where
  implementation : FileSite
  declaration : FileSite
  body : FileSite
  whereUses : List FileSite
  deriving DecidableEq, Repr

structure LeafOrigin where
  implementation : FileSite
  holder : FileSite
  ty : FileSite
  body : FileSite
  deriving DecidableEq, Repr

structure ScopedRoleTrace where
  call : FileSite
  visibleImpls : List FileSite
  bindings : List (String × FileSite)
  seats : List SeatOrigin
  selected : Option FileSite
  producer : FileSite
  left : LeafOrigin
  right : LeafOrigin
  argumentRead : FileSite
  arguments : List FileSite
  deriving DecidableEq, Repr

private def pureLeafOrigin (files : List OriginalFile) (p : PackedEntry)
    (c : GroundChild) (w : WrittenLeaf645) : Option LeafOrigin := do
  return ⟨← originalRow? p c.seat,← originalRow? p c.holder,
    ← relocate files p w.ty.site,← relocate files p w.body.site⟩

structure UpperOriginTrace where
  call : FileSite
  members : List FileSite
  retained : List FileSite
  useSite : Option FileSite
  deriving DecidableEq, Repr

/-- Trial result only. The internal report/wire is retained for C646
comparison. Actual external role and release provenance is reported in
the additional file-qualified trace, not by interpreting old row numbers
as file-local coordinates. -/
inductive Pilot648 where
  | upper (r : MethodReport645) (w : MethodWire646) (tr : UpperOriginTrace)
  | role (r : Report635) (w : Wire635) (trace : ScopedRoleTrace)
  deriving DecidableEq, Repr

def recoverSeat (files : List OriginalFile) (p : PackedEntry)
    (s : Seat2 × I122.BodyEvidence) : Option SeatOrigin := do
  let ws ← s.1.whereReturns.mapM fun t => relocate files p t.bytes
  let body ← relocate files p s.2.origin.site
  return ⟨← originalRow? p s.1.owner,← originalRow? p s.1.roleRow,body,ws⟩

def recoverSelection (p : PackedEntry) (r : Report635) : Option (Option FileSite) :=
  match r.election with
  | some (.kept i) => (originalRow? p i).map some
  | _ => some none

def recoverRoleTrace (files : List OriginalFile) (p : PackedEntry)
    (r : Report635) (w : Wire635) (l rr : WrittenLeaf645) : Option ScopedRoleTrace := do
  let seats ← (w.visits.zip w.bodies).mapM (recoverSeat files p)
  let selected ← recoverSelection p r
  let left ← pureLeafOrigin files p w.release.left l
  let right ← pureLeafOrigin files p w.release.right rr
  let root ← originalRow? p w.release.base.root
  let argumentRead ← relocate files p w.argumentRead.grant.useSite
  let args ← w.inputs.mapM (fun a => relocate files p a.bytes)
  return ⟨p.call,p.visibleImpls,p.bindings,seats,selected,root,left,right,argumentRead,args⟩

def recoverUpperTrace (files : List OriginalFile) (p : PackedEntry) (w : UpperWire)
    (o : OriginalReleaseRead645) : Option UpperOriginTrace := do
  let member ← relocate files p w.origin
  let retained ← [o.left.ty.site,o.left.body.site,o.right.ty.site,o.right.body.site].mapM (relocate files p)
  let useSite ← relocate files p o.readUse
  return ⟨p.call,[member],retained,some useSite⟩

def recoverCollisionTrace (files : List OriginalFile) (p : PackedEntry)
    (a b : Site) : Option UpperOriginTrace := do
  let origins ← [a,b].mapM (relocate files p)
  return ⟨p.call,origins,[],none⟩

def traceOutput (files : List OriginalFile) (p : PackedEntry)
    (report : MethodReport645) (wire : MethodWire646) : Option Pilot648 :=
  match report,wire with
  | .role r,.role w l rr => (recoverRoleTrace files p r w l rr).map (.role r w)
  | .upper _,.upper w o => (recoverUpperTrace files p w o).map (.upper report wire)
  | .upperAmbiguous _ a b,.noConsumerWire =>
    (recoverCollisionTrace files p a b).map (.upper report wire)
  | _,_ => none

/-- Produce the static/visible projection of the authored entry. -/
def prepareEntry648 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option PackedEntry := do
  let root ← readEntry files q.path
  let p ← packEntry root q
  if staticEnvelope p then some p else none

def runPilot648 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot648 := do
  let p ← prepareEntry648 files q
  let (report,wire) ← runKnown646 p.emit.toUTF8 p.blocks.length
  traceOutput files p report wire

/-- Compare the full output, including the file-qualified provenance. -/
def checkPilot648 (files : List OriginalFile) (q : OriginalOccurrence) (c : Pilot648) : Bool :=
  decide (runPilot648 files q = some c)

/-- Static judgment on both visible and private loaded rows. Lexical
readback is separate from both candidate election and outcome checks. -/
def StaticScopeWritten (p : PackedEntry) : Prop :=
  let bytes := (String.intercalate "\n\n" (p.staticBlocks.map (·.text)) ++ "\n").toUTF8
  ∃ f, (match readUpperDoc bytes with
    | some upper => decodeTrial upper.preludeOnlyText.toUTF8
    | none => decodeTrial bytes) = some f ∧ WrittenDecls635 f

theorem static_envelope_exact (p : PackedEntry) :
    staticEnvelope p = true ↔ StaticScopeWritten p := by
  let bytes := (String.intercalate "\n\n" (p.staticBlocks.map (·.text)) ++ "\n").toUTF8
  let dec := match readUpperDoc bytes with
    | some upper => decodeTrial upper.preludeOnlyText.toUTF8
    | none => decodeTrial bytes
  change (dec.isSome && (dec.map checkStaticDecls).getD false) = true ↔
    ∃ f, dec = some f ∧ WrittenDecls635 f
  cases dec <;> simp [static_declarations_written]

def EntryProjectionWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : PackedEntry) : Prop :=
  ∃ e, EntryReadWritten files q.path e ∧ PackedWritten e q p ∧ StaticScopeWritten p

theorem prepare_entry_exact (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry) :
    prepareEntry648 files q = some p ↔ EntryProjectionWritten files q p := by
  unfold prepareEntry648 EntryProjectionWritten
  constructor
  · intro h
    obtain ⟨e,a,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,b,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next ok =>
      obtain rfl := Option.some.inj h
      exact ⟨e,(direct_entry_exact _ _ _).mp a,(pack_entry_exact _ _ _).mp b,
        (static_envelope_exact _).mp ok⟩
    · contradiction
  · rintro ⟨e,o,s,well⟩
    simp only [Option.bind_eq_bind,(direct_entry_exact _ _ _).mpr o,
      (pack_entry_exact _ _ _).mpr s,(static_envelope_exact _).mpr well,
      Option.bind_some,ite_true]

def RowOriginWritten (p : PackedEntry) (i : Nat) (s : FileSite) : Prop :=
  ∃ b, p.blocks[i]? = some b ∧ s = b.original.origin

theorem row_at_exact (p : PackedEntry) (i : Nat) (s : FileSite) :
    originalRow? p i = some s ↔ RowOriginWritten p i s := by
  simp only [originalRow?,RowOriginWritten,Option.map_eq_some_iff]
  constructor
  · rintro ⟨b,h,q⟩
    exact ⟨b,h,q.symm⟩
  · rintro ⟨b,h,q⟩
    exact ⟨b,h,q.symm⟩

def CarrierSeatWritten (files : List OriginalFile) (p : PackedEntry)
    (s : Seat2 × I122.BodyEvidence) (out : SeatOrigin) : Prop :=
  RowOriginWritten p s.1.owner out.implementation ∧
  RowOriginWritten p s.1.roleRow out.declaration ∧
  OriginalSiteWritten files p s.2.origin.site out.body ∧
  Corresponds (fun t v => OriginalSiteWritten files p t.bytes v) s.1.whereReturns out.whereUses

theorem seat_trace_exact (files : List OriginalFile) (p : PackedEntry)
    (s : Seat2 × I122.BodyEvidence) (out : SeatOrigin) :
    recoverSeat files p s = some out ↔ CarrierSeatWritten files p s out := by
  unfold recoverSeat CarrierSeatWritten
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ws,w,body,b,impl,i,role,r,h⟩
    cases Option.some.inj h
    exact ⟨(row_at_exact _ _ _).mp i,(row_at_exact _ _ _).mp r,
      (original_site_exact _ _ _ _).mp b,
      (map_read_exact _ _ (fun t v => original_site_exact files p t.bytes v) _ _).mp w⟩
  · rintro ⟨i,r,b,w⟩
    exact ⟨out.whereUses,
      (map_read_exact _ _ (fun t v => original_site_exact files p t.bytes v) _ _).mpr w,
      out.body,(original_site_exact _ _ _ _).mpr b,out.implementation,(row_at_exact _ _ _).mpr i,
      out.declaration,(row_at_exact _ _ _).mpr r,by cases out; rfl⟩

def LeafTraceWritten (files : List OriginalFile) (p : PackedEntry) (c : GroundChild)
    (w : WrittenLeaf645) (o : LeafOrigin) : Prop :=
  RowOriginWritten p c.seat o.implementation ∧ RowOriginWritten p c.holder o.holder ∧
  OriginalSiteWritten files p w.ty.site o.ty ∧ OriginalSiteWritten files p w.body.site o.body

theorem leaf_trace_exact (files : List OriginalFile) (p : PackedEntry) (c : GroundChild)
    (w : WrittenLeaf645) (o : LeafOrigin) :
    pureLeafOrigin files p c w = some o ↔ LeafTraceWritten files p c w o := by
  simp only [pureLeafOrigin,LeafTraceWritten,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x,i,y,j,a,k,b,l,h⟩
    cases Option.some.inj h
    exact ⟨(row_at_exact _ _ _).mp i,(row_at_exact _ _ _).mp j,
      (original_site_exact _ _ _ _).mp k,(original_site_exact _ _ _ _).mp l⟩
  · rintro ⟨i,j,k,l⟩
    exact ⟨o.implementation,(row_at_exact _ _ _).mpr i,o.holder,(row_at_exact _ _ _).mpr j,
      o.ty,(original_site_exact _ _ _ _).mpr k,o.body,(original_site_exact _ _ _ _).mpr l,
      by cases o; rfl⟩

def SelectionTraceWritten (p : PackedEntry) (r : Report635) (s : Option FileSite) : Prop :=
  match r.election with
  | some (.kept i) => ∃ v, s = some v ∧ RowOriginWritten p i v
  | _ => s = none

theorem selection_trace_exact (p : PackedEntry) (r : Report635) (s : Option FileSite) :
    recoverSelection p r = some s ↔ SelectionTraceWritten p r s := by
  unfold recoverSelection SelectionTraceWritten
  split
  · simp only [Option.map_eq_some_iff,row_at_exact]
    constructor
    · rintro ⟨v,h,eq⟩
      exact ⟨v,eq.symm,h⟩
    · rintro ⟨v,eq,h⟩
      exact ⟨v,h,eq.symm⟩
  · simp [eq_comm]

/-- Source relation for every role-provenance field of an already known
report. Physical graph obligations remain in AnswerWritten646. -/
def RoleTraceWritten (files : List OriginalFile) (p : PackedEntry) (r : Report635)
    (w : Wire635) (l rr : WrittenLeaf645) (o : ScopedRoleTrace) : Prop :=
  o.call = p.call ∧ o.visibleImpls = p.visibleImpls ∧ o.bindings = p.bindings ∧
  Corresponds (CarrierSeatWritten files p) (w.visits.zip w.bodies) o.seats ∧
  SelectionTraceWritten p r o.selected ∧
  LeafTraceWritten files p w.release.left l o.left ∧
  LeafTraceWritten files p w.release.right rr o.right ∧
  RowOriginWritten p w.release.base.root o.producer ∧
  OriginalSiteWritten files p w.argumentRead.grant.useSite o.argumentRead ∧
  Corresponds (fun a b => OriginalSiteWritten files p a.bytes b) w.inputs o.arguments

theorem role_trace_exact (files : List OriginalFile) (p : PackedEntry) (r : Report635)
    (w : Wire635) (l rr : WrittenLeaf645) (o : ScopedRoleTrace) :
    recoverRoleTrace files p r w l rr = some o ↔ RoleTraceWritten files p r w l rr o := by
  simp only [recoverRoleTrace,RoleTraceWritten,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨seats,se,chosen,ch,left,le,right,ri,root,ro,arg,ar,args,as_,h⟩
    cases Option.some.inj h
    exact ⟨rfl,rfl,rfl,(map_read_exact _ _ (seat_trace_exact files p) _ _).mp se,
      (selection_trace_exact _ _ _).mp ch,(leaf_trace_exact _ _ _ _ _).mp le,
      (leaf_trace_exact _ _ _ _ _).mp ri,(row_at_exact _ _ _).mp ro,
      (original_site_exact _ _ _ _).mp ar,
      (map_read_exact _ _ (fun a b => original_site_exact files p a.bytes b) _ _).mp as_⟩
  · rintro ⟨call,vis,bins,se,ch,le,ri,ro,ar,as_⟩
    exact ⟨o.seats,(map_read_exact _ _ (seat_trace_exact files p) _ _).mpr se,
      o.selected,(selection_trace_exact _ _ _).mpr ch,
      o.left,(leaf_trace_exact _ _ _ _ _).mpr le,o.right,(leaf_trace_exact _ _ _ _ _).mpr ri,
      o.producer,(row_at_exact _ _ _).mpr ro,o.argumentRead,(original_site_exact _ _ _ _).mpr ar,
      o.arguments,(map_read_exact _ _ (fun a b => original_site_exact files p a.bytes b) _ _).mpr as_,
      by cases o; simp_all⟩

def UpperTraceWritten (files : List OriginalFile) (p : PackedEntry) (w : UpperWire)
    (o : OriginalReleaseRead645) (t : UpperOriginTrace) : Prop :=
  t.call = p.call ∧
  (∃ member, t.members = [member] ∧ OriginalSiteWritten files p w.origin member) ∧
  Corresponds (OriginalSiteWritten files p) [o.left.ty.site,o.left.body.site,o.right.ty.site,o.right.body.site] t.retained ∧
  ∃ s, t.useSite = some s ∧ OriginalSiteWritten files p o.readUse s

theorem upper_trace_exact (files : List OriginalFile) (p : PackedEntry) (w : UpperWire)
    (o : OriginalReleaseRead645) (t : UpperOriginTrace) :
    recoverUpperTrace files p w o = some t ↔ UpperTraceWritten files p w o t := by
  simp only [recoverUpperTrace,UpperTraceWritten,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨member,m,held,h,used,u,eq⟩
    cases Option.some.inj eq
    exact ⟨rfl,⟨member,rfl,(original_site_exact _ _ _ _).mp m⟩,
      (map_read_exact _ _ (original_site_exact files p) _ _).mp h,
      ⟨used,rfl,(original_site_exact _ _ _ _).mp u⟩⟩
  · rintro ⟨call,⟨m,ms,me⟩,rs,⟨u,us,ue⟩⟩
    exact ⟨m,(original_site_exact _ _ _ _).mpr me,t.retained,
      (map_read_exact _ _ (original_site_exact files p) _ _).mpr rs,
      u,(original_site_exact _ _ _ _).mpr ue,by cases t; simp_all⟩

def CollisionTraceWritten (files : List OriginalFile) (p : PackedEntry)
    (a b : Site) (t : UpperOriginTrace) : Prop :=
  t.call = p.call ∧ Corresponds (OriginalSiteWritten files p) [a,b] t.members ∧
  t.retained = [] ∧ t.useSite = none

theorem collision_trace_exact (files : List OriginalFile) (p : PackedEntry)
    (a b : Site) (t : UpperOriginTrace) :
    recoverCollisionTrace files p a b = some t ↔ CollisionTraceWritten files p a b t := by
  simp only [recoverCollisionTrace,CollisionTraceWritten,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ms,rd,eq⟩
    cases Option.some.inj eq
    exact ⟨rfl,(map_read_exact _ _ (original_site_exact files p) _ _).mp rd,rfl,rfl⟩
  · rintro ⟨call,rd,rs,us⟩
    exact ⟨t.members,(map_read_exact _ _ (original_site_exact files p) _ _).mpr rd,
      by cases t; simp_all⟩

def TracedAnswerWritten (files : List OriginalFile) (p : PackedEntry)
    (r : MethodReport645) (w : MethodWire646) (report : Pilot648) : Prop :=
  match r,w,report with
  | .role c,.role v l rr,.role c' v' t =>
    c' = c ∧ v' = v ∧ RoleTraceWritten files p c v l rr t
  | .upper _,.upper v o,.upper a b t =>
    a = r ∧ b = w ∧ UpperTraceWritten files p v o t
  | .upperAmbiguous _ a b,.noConsumerWire,.upper r' w' t =>
    r' = r ∧ w' = w ∧ CollisionTraceWritten files p a b t
  | _,_,_ => False

theorem traced_answer_exact (files : List OriginalFile) (p : PackedEntry)
    (r : MethodReport645) (w : MethodWire646) (report : Pilot648) :
    traceOutput files p r w = some report ↔ TracedAnswerWritten files p r w report := by
  cases r <;> cases w <;> cases report <;>
    simp [traceOutput,TracedAnswerWritten,role_trace_exact,upper_trace_exact,collision_trace_exact] <;>
    grind

/-- Checked pilot output reconstructs the independent written lexical
scope, scoped old source meaning, physical payload, and original windows. -/
theorem pilot_reverse (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot648)
    (ok : checkPilot648 files q out = true) :
    ∃ p src r w, EntryProjectionWritten files q p ∧
      SourceWritten645 p.emit.toUTF8 p.blocks.length src ∧
      AnswerWritten646 p.emit.toUTF8 p.blocks.length src r w ∧
      TracedAnswerWritten files p r w out := by
  have h : runPilot648 files q = some out := of_decide_eq_true ok
  unfold runPilot648 at h
  obtain ⟨p,pd,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨r,w⟩,rw,h⟩ := Option.bind_eq_some_iff.mp h
  have verified : checkKnown646 p.emit.toUTF8 p.blocks.length r w = true := decide_eq_true rw
  obtain ⟨src,srcProof,ans⟩ := scoped_role_reverse646 _ _ _ _ verified
  exact ⟨p,src,r,w,(prepare_entry_exact _ _ _).mp pd,srcProof,ans,
    (traced_answer_exact _ _ _ _ _).mp h⟩

/-- Assembly lemma. The remaining forward obligation is to derive the
existence of the original trace from the independent written input,
not to assume it in the main statement. -/
theorem pilot_reassemble (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry)
    (r : MethodReport645) (w : MethodWire646) (out : Pilot648)
    (pWell : EntryProjectionWritten files q p)
    (wCheck : checkKnown646 p.emit.toUTF8 p.blocks.length r w = true)
    (oWell : TracedAnswerWritten files p r w out) :
    checkPilot648 files q out = true := by
  have old : runKnown646 p.emit.toUTF8 p.blocks.length = some (r,w) :=
    of_decide_eq_true wCheck
  have new := (traced_answer_exact _ _ _ _ _).mpr oWell
  apply decide_eq_true
  simp only [runPilot648,Option.bind_eq_bind,(prepare_entry_exact _ _ _).mpr pWell,Option.bind_some,old,new]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
