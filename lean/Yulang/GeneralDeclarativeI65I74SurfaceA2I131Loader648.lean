import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Proof646

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

/-- A workspace input names each original file and supplies its complete bytes.
The reader does not consult any other filesystem or inferred module closure. -/
structure OriginalFile where
  path : String
  bytes : ByteArray

/-- The file and row of the authored consumer occurrence. The row is
zero-based among the canonical blocks, counting both terminal call rows. -/
structure OriginalOccurrence where
  path : String
  row : Nat
  deriving DecidableEq, Repr

/-- A byte location is file-qualified before any repacking. -/
structure FileSite where
  path : String
  row : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure Block where
  text : String
  origin : FileSite
  deriving DecidableEq, Repr

private def uniqueFile (files : List OriginalFile) (path : String) : Option OriginalFile :=
  match files.filter (fun file => file.path == path) with
  | [file] => some file
  | _ => none

private def locateBlocks (file : OriginalFile) : List String → Nat → Nat → List Block
  | [], _, _ => []
  | text :: rest, row, lo =>
      let hi := lo + text.utf8ByteSize
      ⟨text,⟨file.path,row,lo,hi⟩⟩ :: locateBlocks file rest (row+1) (hi+2)

/-- Read the original UTF-8, and attest each block against its original
byte window before any visibility prefix is stripped. -/
def readOriginalBlocks (file : OriginalFile) : Option (List Block) := do
  let text ← String.fromUTF8? file.bytes
  let body ← unframe text "" "\n"
  let parts := splitAll body "\n\n"
  if parts.any (·.isEmpty) || body != String.intercalate "\n\n" parts ||
      !(decide (text.toUTF8 = file.bytes)) then none else
    let bs := locateBlocks file parts 0 0
    if bs.all (fun b => b.origin.lo < b.origin.hi && b.origin.hi ≤ file.bytes.size &&
        decide (file.bytes.extract b.origin.lo b.origin.hi = b.text.toUTF8)) then some bs else none

/-- The direct-file scope uses a literal unqualified identifier followed
by a semicolon, not a name inferred from an existing neighboring file. -/
def readDirectMod (block : Block) : Option String := do
  let name ← ident (← unframe block.text "mod " ";")
  if block.text == "mod " ++ name ++ ";" then some name else none

/-- A small candidate for explicit local name binding. No glob, version,
alias, or re-export is implemented by this reader. -/
def readDirectUse (block : Block) : Option (String × String) := do
  let (m,n) ← split2 (← unframe block.text "use " "") "::"
  let a ← ident m
  let b ← ident n
  if block.text == "use " ++ a ++ "::" ++ b then some (a,b) else none

structure DirectChild where
  name : String
  declaredAt : FileSite
  file : OriginalFile
  blocks : List Block

/-- Only the name.yu layout is implemented. If the alternative exists,
reject the input as outside this slice, even if name.yu also exists. -/
def readChild (files : List OriginalFile) (decl : Block) : Option DirectChild := do
  let name ← readDirectMod decl
  if files.any (fun file => file.path == name ++ "/mod.yu") then none else
    let file ← uniqueFile files (name ++ ".yu")
    let blocks ← readOriginalBlocks file
    return ⟨name,decl.origin,file,blocks⟩

structure ReadEntry where
  file : OriginalFile
  directives : List Block
  children : List DirectChild
  nameUses : List (String × String)
  core : List Block

def entryShapeOK (path : String) (children : List DirectChild)
    (nameUses : List (String × String)) (core : List Block) : Bool :=
  let names := children.map DirectChild.name
  decide names.Nodup && !(children.any (fun c => c.file.path == path)) &&
    !(children.any (fun c => c.blocks.any (fun b => b.text.startsWith "mod "))) &&
    nameUses.all (fun u => names.contains u.1) && !core.isEmpty

/-- Locate only direct loads written in this actual entry. Entry-level
directives precede the old core. Nested loading is outside this slice;
uses are read as source data, not yet bound to authored declarations. -/
def readEntry (files : List OriginalFile) (path : String) : Option ReadEntry := do
  let _ ← ident (← unframe path "" ".yu")
  let file ← uniqueFile files path
  let bs ← readOriginalBlocks file
  let directives := bs.takeWhile (fun b => b.text.startsWith "mod " || b.text.startsWith "use ")
  let core := bs.drop directives.length
  let mods := directives.filter (·.text.startsWith "mod ")
  let uses := directives.filter (·.text.startsWith "use ")
  let children ← mods.mapM (readChild files)
  let nameUses ← uses.mapM readDirectUse
  if entryShapeOK path children nameUses core then
    return ⟨file,directives,children,nameUses,core⟩
  else none

/-- Independent byte-window condition used by later provenance receipts. -/
def IsOriginalBlock (file : OriginalFile) (b : Block) : Prop :=
  b.origin.path = file.path ∧ b.origin.lo < b.origin.hi ∧
    b.origin.hi ≤ file.bytes.size ∧
    file.bytes.extract b.origin.lo b.origin.hi = b.text.toUTF8

private theorem locateBlocks_path (file : OriginalFile) (parts : List String)
    (row lo : Nat) (b : Block) (h : b ∈ locateBlocks file parts row lo) :
    b.origin.path = file.path := by
  induction parts generalizing row lo with
  | nil => simp [locateBlocks] at h
  | cons text rest ih =>
    simp only [locateBlocks, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact ih _ _ h

/-- Written finite lexical partition of the original bytes. Only lexical
string operations occur here; no declarations or answers are lowered. -/
def BlocksWritten (file : OriginalFile) (bs : List Block) : Prop :=
  ∃ text body, String.fromUTF8? file.bytes = some text ∧ unframe text "" "\n" = some body ∧
    let parts := splitAll body "\n\n"
    parts.any (·.isEmpty) = false ∧ body = String.intercalate "\n\n" parts ∧
    text.toUTF8 = file.bytes ∧ bs = locateBlocks file parts 0 0 ∧
    ∀ b ∈ bs, IsOriginalBlock file b

theorem original_blocks_exact (file : OriginalFile) (bs : List Block) :
    readOriginalBlocks file = some bs ↔ BlocksWritten file bs := by
  unfold readOriginalBlocks BlocksWritten
  constructor
  · intro read
    obtain ⟨text,decoded,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨body,framed,read⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at read
    split at read
    · contradiction
    next correct =>
      split at read
      next allGood =>
        have bsEq := (Option.some.inj read).symm
        rw [Bool.not_eq_true] at correct
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at correct
        have bytesEq := correct.2
        have same : text.toUTF8 = file.bytes := by
          simpa using bytesEq
        refine ⟨text,body,decoded,framed,correct.1.1,correct.1.2,same,bsEq,?_⟩
        intro b mem
        rw [bsEq] at mem
        have prop := (List.all_eq_true.mp allGood) b mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at prop
        exact ⟨locateBlocks_path _ _ _ _ _ mem,prop.1.1,prop.1.2,prop.2⟩
      · contradiction
  · rintro ⟨text,body,decoded,framed,empty,bodyEq,bytesEq,bsEq,all⟩
    have h : (locateBlocks file (splitAll body "\n\n") 0 0).all (fun b =>
        b.origin.lo < b.origin.hi && b.origin.hi ≤ file.bytes.size &&
        decide (file.bytes.extract b.origin.lo b.origin.hi = b.text.toUTF8)) = true := by
      apply List.all_eq_true.mpr
      intro b mem
      have a := all b (bsEq ▸ mem)
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using
        (show (b.origin.lo < b.origin.hi ∧ b.origin.hi ≤ file.bytes.size) ∧
          file.bytes.extract b.origin.lo b.origin.hi = b.text.toUTF8 from ⟨⟨a.2.1,a.2.2.1⟩,a.2.2.2⟩)
    have guard :
        (((splitAll body "\n\n").any (·.isEmpty) ||
          body != String.intercalate "\n\n" (splitAll body "\n\n")) ||
          !decide (text.toUTF8 = file.bytes)) = false :=
      Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr
        ⟨empty,by simpa only [bne_eq_false_iff_eq] using bodyEq⟩,by simp only [bytesEq,decide_true,Bool.not_true]⟩
    simp only [Option.bind_eq_bind,decoded,framed,Option.bind_some,guard,Bool.false_eq_true,ite_false,h,ite_true,bsEq]

/-- The direct module edge is read from a literal declaration and does
not follow from the mere availability of the child bytes. -/
def ModWritten (b : Block) (name : String) : Prop :=
  ∃ raw, unframe b.text "mod " ";" = some raw ∧ ident raw = some name ∧
    b.text = "mod " ++ name ++ ";"

theorem direct_mod_exact (b : Block) (n : String) : readDirectMod b = some n ↔ ModWritten b n := by
  unfold readDirectMod ModWritten
  constructor
  · intro h
    obtain ⟨raw,frame,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,name,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next correct =>
      have eq := Option.some.inj h
      subst k
      exact ⟨raw,frame,name,beq_iff_eq.mp correct⟩
    · contradiction
  · rintro ⟨raw,frame,name,same⟩
    simp only [Option.bind_eq_bind,frame,Option.bind_some,name]
    simp only [same,beq_self_eq_true,ite_true]

/-- Root-to-child loading judgment. The target is the unique matching
path in the supplied file bundle and its block origins are authoritative. -/
def ChildWritten (files : List OriginalFile) (b : Block) (c : DirectChild) : Prop :=
  ModWritten b c.name ∧ c.declaredAt = b.origin ∧
  files.any (fun file => file.path == c.name ++ "/mod.yu") = false ∧
  files.filter (fun file => file.path == c.name ++ ".yu") = [c.file] ∧
  BlocksWritten c.file c.blocks

theorem direct_child_exact (files : List OriginalFile) (b : Block) (c : DirectChild) :
    readChild files b = some c ↔ ChildWritten files b c := by
  unfold readChild ChildWritten
  constructor
  · intro read
    obtain ⟨n,decl,read⟩ := Option.bind_eq_some_iff.mp read
    split at read
    · contradiction
    next absent =>
      obtain ⟨file,found,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨bs,blocks,read⟩ := Option.bind_eq_some_iff.mp read
      cases Option.some.inj read
      have pick : files.filter (fun f => f.path == n ++ ".yu") = [file] := by
        unfold uniqueFile at found
        split at found <;> simp_all
      exact ⟨(direct_mod_exact _ _).mp decl,rfl,(by simpa only [Bool.not_eq_true] using absent),
        pick,(original_blocks_exact _ _).mp blocks⟩
  · rintro ⟨decl,loc,absent,pick,blocks⟩
    rcases c with ⟨n,site,file,bs⟩
    dsimp only at loc
    subst site
    change ModWritten b n at decl
    change files.any (fun f => f.path == n ++ "/mod.yu") = false at absent
    change files.filter (fun f => f.path == n ++ ".yu") = [file] at pick
    change BlocksWritten file bs at blocks
    simp only [Option.bind_eq_bind,(direct_mod_exact _ _).mpr decl,absent,Bool.false_eq_true,ite_false,uniqueFile,pick,Option.bind_some,
      (original_blocks_exact _ _).mpr blocks]
    rfl

/-- Explicit narrow qualified reference, tied to its exact spelling. -/
def UseWritten (b : Block) (used : String × String) : Prop :=
  ∃ raw m n, unframe b.text "use " "" = some raw ∧ split2 raw "::" = some (m,n) ∧
    ident m = some used.1 ∧ ident n = some used.2 ∧
    b.text = "use " ++ used.1 ++ "::" ++ used.2

theorem direct_use_exact (b : Block) (used : String × String) :
    readDirectUse b = some used ↔ UseWritten b used := by
  unfold readDirectUse UseWritten
  constructor
  · intro h
    obtain ⟨raw,fr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨m,n⟩,sp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,am,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,cn,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next equal =>
      have eq := Option.some.inj h
      subst used
      exact ⟨raw,m,n,fr,sp,am,cn,beq_iff_eq.mp equal⟩
    · contradiction
  · rintro ⟨raw,m,n,fr,sp,am,cn,eq⟩
    simp only [Option.bind_eq_bind,fr,sp,am,cn,Option.bind_some]
    simp only [eq,beq_self_eq_true,ite_true]

/-- Elementwise ordered relational correspondence, with no dropped or
duplicate entry independent of the source list. -/
def Corresponds (P : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => P x y ∧ Corresponds P xs ys
  | _,_ => False

theorem map_read_exact (f : α → Option β) (R : α → β → Prop)
    (exactRead : ∀ a b, f a = some b ↔ R a b) (as : List α) (bs : List β) :
    as.mapM f = some bs ↔ Corresponds R as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [Corresponds]
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Corresponds]
      constructor
      · rintro ⟨b,_,cs,_,h⟩
        cases h
      · intro h
        exact h.elim
    | cons b bs =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Corresponds]
      constructor
      · rintro ⟨c,h,cs,j,eq⟩
        have both : c :: cs = b :: bs := Option.some.inj eq
        obtain ⟨rfl,rfl⟩ := List.cons.inj both
        exact ⟨(exactRead _ _).mp h,(ih _).mp j⟩
      · rintro ⟨h,j⟩
        exact ⟨b,(exactRead _ _).mpr h,bs,(ih _).mpr j,rfl⟩

private def EntryShapeWritten (path : String) (children : List DirectChild)
    (nameUses : List (String × String)) (core : List Block) : Prop :=
  (children.map DirectChild.name).Nodup ∧
  (∀ c ∈ children, c.file.path ≠ path) ∧
  (∀ c ∈ children, ∀ b ∈ c.blocks, b.text.startsWith "mod " = false) ∧
  (∀ u ∈ nameUses, u.1 ∈ children.map DirectChild.name) ∧
  core ≠ []

private theorem entry_shape_exact (path : String) (children : List DirectChild)
    (nameUses : List (String × String)) (core : List Block) :
    entryShapeOK path children nameUses core = true ↔ EntryShapeWritten path children nameUses core := by
  simp [entryShapeOK, EntryShapeWritten, and_assoc]

/-- Declarative direct loading and directive binding in the lexical
entry envelope. Expanding the written edges gives exactly the children,
not a supplied candidate list or a guessed scope. -/
def EntryReadWritten (files : List OriginalFile) (path : String)
    (r : ReadEntry) : Prop :=
  (∃ raw n, unframe path "" ".yu" = some raw ∧ ident raw = some n) ∧
  files.filter (fun file => file.path == path) = [r.file] ∧
  (∃ bs, BlocksWritten r.file bs ∧
    r.directives = bs.takeWhile (fun b => b.text.startsWith "mod " || b.text.startsWith "use ") ∧
    r.core = bs.drop r.directives.length) ∧
  Corresponds (ChildWritten files) (r.directives.filter (·.text.startsWith "mod ")) r.children ∧
  Corresponds UseWritten (r.directives.filter (·.text.startsWith "use ")) r.nameUses ∧
  EntryShapeWritten path r.children r.nameUses r.core

/-- Both directions of the original direct-loader relation, including
loading uniqueness, closed explicit module uses and exact locations. -/
theorem direct_entry_exact (files : List OriginalFile) (path : String) (r : ReadEntry) :
    readEntry files path = some r ↔ EntryReadWritten files path r := by
  unfold readEntry EntryReadWritten
  constructor
  · intro h
    obtain ⟨raw,fr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,nm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨file,fi,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs,bl,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨children,ch,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨uses,us,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next shape =>
      cases Option.some.inj h
      have pick : files.filter (fun f => f.path == path) = [file] := by
        unfold uniqueFile at fi
        split at fi <;> simp_all
      exact ⟨⟨raw,n,fr,nm⟩,pick,⟨bs,(original_blocks_exact _ _).mp bl,rfl,rfl⟩,
        (map_read_exact _ _ (direct_child_exact files) _ _).mp ch,
        (map_read_exact _ _ direct_use_exact _ _).mp us,
        (entry_shape_exact _ _ _ _).mp shape⟩
    · contradiction
  · rintro ⟨⟨raw,n,fr,nm⟩,pick,⟨bs,bl,ds,cs⟩,ch,us,shape⟩
    have ch' := (map_read_exact _ _ (direct_child_exact files) _ _).mpr ch
    have us' := (map_read_exact _ _ direct_use_exact _ _).mpr us
    have bl' := (original_blocks_exact _ _).mpr bl
    have shape' := (entry_shape_exact _ _ _ _).mpr shape
    simp only [Option.bind_eq_bind,fr,nm,Option.bind_some,uniqueFile,pick,bl',← ds,
      ch',us',← cs,shape',ite_true]
    cases r
    rfl

/-- Every published block refers to that file's actual nonempty byte
slice. This does not assert that it is a valid Yulang declaration. -/
theorem readOriginalBlocks_authentic {file : OriginalFile} {bs : List Block}
    (read : readOriginalBlocks file = some bs) {b : Block} (member : b ∈ bs) :
    IsOriginalBlock file b := by
  unfold readOriginalBlocks at read
  obtain ⟨text,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨body,_,read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · contradiction
  split at read
  next h =>
    have eq := Option.some.inj read
    subst bs
    have prop := (List.all_eq_true.mp h) b member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at prop
    exact ⟨locateBlocks_path _ _ _ _ _ member,prop.1.1,prop.1.2,prop.2⟩
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
