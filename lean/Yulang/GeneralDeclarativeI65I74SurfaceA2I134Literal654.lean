import Yulang.GeneralDeclarativeI65I74SurfaceA2I134WhereLeaf654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

structure LiteralMember654 where
  method : NameWindow
  value : String
  bodyAt : FileSite
  fromDefault : Bool
  deriving DecidableEq, Repr

def literalSeparator := " y = "

def separatorSite (n : NameWindow) : FileSite :=
  {n.site with lo := n.site.hi, hi := n.site.hi + literalSeparator.utf8ByteSize}

def literalValueSite (n : NameWindow) (text : String) : FileSite :=
  let lo := (separatorSite n).hi
  {n.site with lo, hi := lo + (Body.string text).emit.utf8ByteSize}

def fileAtName (files : List OriginalFile) (n : NameWindow) : List OriginalFile :=
  files.filter (fun f => f.path == n.site.path)

/-- Compare the original name, the original separator bytes and the exact
UTF-8 body token. The newline terminates the body in this slice. -/
def readLiteralAt (files : List OriginalFile) (n : NameWindow) (dflt : Bool) :
    Option LiteralMember654 := do
  let _ ← certifySlice files n.site n.name
  let sep ← certifySlice files (separatorSite n) literalSeparator
  let f ← unique (fileAtName files n)
  let tail ← String.fromUTF8? (f.bytes.extract sep.hi f.bytes.size)
  let line ← (splitAll tail "\n").head?
  let .string s ← parseBody line | none
  if line = (Body.string s).emit then
    return ⟨n,s,← certifySlice files (literalValueSite n s) line,dflt⟩
  else none

def LiteralAtWritten (files : List OriginalFile) (n : NameWindow) (dflt : Bool)
    (out : LiteralMember654) : Prop :=
  out.method = n ∧ out.fromDefault = dflt ∧
  WindowInOriginal files n.name.toUTF8 n.site ∧
  WindowInOriginal files literalSeparator.toUTF8 (separatorSite n) ∧
  out.bodyAt = literalValueSite n out.value ∧
  WindowInOriginal files (Body.string out.value).emit.toUTF8 out.bodyAt ∧
  ∃ f tail line, fileAtName files n = [f] ∧
    String.fromUTF8? (f.bytes.extract (separatorSite n).hi f.bytes.size) = some tail ∧
    (splitAll tail "\n").head? = some line ∧ parseBody line = some (.string out.value) ∧
    line = (Body.string out.value).emit

theorem literal_at_exact (files : List OriginalFile) (n : NameWindow) (dflt : Bool)
    (out : LiteralMember654) :
    readLiteralAt files n dflt = some out ↔ LiteralAtWritten files n dflt out := by
  constructor
  · intro h
    unfold readLiteralAt at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨ns,nr,sep,sr,f,fr,tail,tr,line,lr,v,vr,rest⟩ := h
    cases v with
    | ctor => contradiction
    | string value =>
      have look : (if line = (Body.string value).emit then
        (certifySlice files (literalValueSite n value) line).bind
          (fun s => some ⟨n,value,s,dflt⟩) else none) = some out := rest
      split at look
      · rename_i eq
        obtain ⟨s,ss,same⟩ := Option.bind_eq_some_iff.mp look
        cases Option.some.inj same
        obtain ⟨nEq,nBytes⟩ := (certify_original_exact _ _ _ _).mp nr
        obtain ⟨sepEq,sepBytes⟩ := (certify_original_exact _ _ _ _).mp sr
        obtain ⟨bodyEq,bodyBytes⟩ := (certify_original_exact _ _ _ _).mp ss
        exact ⟨rfl,rfl,nEq ▸ nBytes,sepEq ▸ sepBytes,bodyEq,eq ▸ bodyBytes,
          f,tail,line,(unique_exact _ _).mp fr,sepEq ▸ tr,lr,vr,eq⟩
      · contradiction
  · rintro ⟨rfl,rfl,hNames,hSep,bodyAt,bodyBytes,f,tail,line,hf,tr,lr,vr,eq⟩
    have nr := (certify_original_exact _ _ _ _).mpr ⟨rfl,hNames⟩
    have sr := (certify_original_exact _ _ _ _).mpr ⟨rfl,hSep⟩
    have fr := (unique_exact _ _).mpr hf
    have br : certifySlice files (literalValueSite _ out.value) line = some out.bodyAt :=
      (certify_original_exact _ _ _ _).mpr ⟨bodyAt,eq.symm ▸ bodyBytes⟩
    cases out
    dsimp only at *
    rw [eq] at vr br lr
    simp [readLiteralAt,nr,sr,fr,tr,lr,vr,br]

def knownBinaryRole (e : ReadEntry) (name : String) : List (Block × Role2) :=
  (readsAt readEntryRole (entryRoleBlocks e)).filter (fun x => x.2.declaration.name == name)

def defaultPrefix (b : Block) (r : Role2) : String :=
  String.intercalate "\n" ((splitAll b.text "\n").take (r.declaration.types.length+2)) ++ "\n    our x."

def fallbackMethodName (b : Block) (r : Role2) : NameWindow :=
  originalName b (defaultPrefix b r) r.declaration.method

def selectLiteralMember (files : List OriginalFile) (e : ReadEntry)
    (h : WhereCandidate654) (method : String) : Option LiteralMember654 := do
  let (b,r) ← unique (knownBinaryRole e h.head.head.role)
  if r.arity = 2 ∧ r.declaration.method = method ∧ r.declaration.returns = "str" ∧
      r.declaration.types = [] then
    match h.methods.own.filter (fun x => x.name == method) with
    | [m] => readLiteralAt files m false
    | [] =>
      let (n,.string expected) ← r.declaration.defaultBody | none
      if n = method then
        let saved ← readLiteralAt files (fallbackMethodName b r) true
        if saved.value = expected then some saved else none
      else none
    | _ => none
  else none

def ReadableLiteralRole (r : Role2) (method : String) : Prop :=
  r.arity = 2 ∧ r.declaration.method = method ∧ r.declaration.returns = "str" ∧
    r.declaration.types = []

def LiteralSelectionWritten (files : List OriginalFile) (e : ReadEntry)
    (h : WhereCandidate654) (method : String) (out : LiteralMember654) : Prop :=
  ∃ b r, knownBinaryRole e h.head.head.role = [(b,r)] ∧ ReadableLiteralRole r method ∧
    ((∃ found, h.methods.own.filter (fun x => x.name == method) = [found] ∧
        LiteralAtWritten files found false out) ∨
      (h.methods.own.filter (fun x => x.name == method) = [] ∧
        r.declaration.defaultBody = some (method,.string out.value) ∧
        LiteralAtWritten files (fallbackMethodName b r) true out))

theorem select_literal_exact (files : List OriginalFile) (e : ReadEntry)
    (h : WhereCandidate654) (method : String) (out : LiteralMember654) :
    selectLiteralMember files e h method = some out ↔ LiteralSelectionWritten files e h method out := by
  constructor
  · intro read
    unfold selectLiteralMember at read
    obtain ⟨⟨b,r⟩,lookup,rest⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at rest
    split at rest
    · rename_i role
      split at rest
      next found solitary =>
        exact ⟨b,r,(unique_exact _ _).mp lookup,role,Or.inl
          ⟨found,solitary,(literal_at_exact _ _ _ _).mp rest⟩⟩
      next absent =>
        obtain ⟨⟨name,body⟩,bod,rest⟩ := Option.bind_eq_some_iff.mp rest
        cases body with
        | ctor => contradiction
        | string expected =>
          change (if name = method then
            (readLiteralAt files (fallbackMethodName b r) true).bind
              (fun m => if m.value = expected then some m else none)
            else none) = some out at rest
          split at rest
          · rename_i holdName
            obtain ⟨saved,was,claim⟩ := Option.bind_eq_some_iff.mp rest
            split at claim
            · rename_i holdBody
              cases Option.some.inj claim
              exact ⟨b,r,(unique_exact _ _).mp lookup,role,Or.inr
                ⟨absent,holdName ▸ holdBody.symm ▸ bod,(literal_at_exact _ _ _ _).mp was⟩⟩
            · contradiction
          · contradiction
      next => contradiction
    · contradiction
  · rintro ⟨b,r,one,role,body⟩
    have read := (unique_exact _ _).mpr one
    rcases body with ⟨found,one,lit⟩ | ⟨none,bod,lit⟩
    · simp [selectLiteralMember,read,ReadableLiteralRole] at role ⊢
      simp [role,one,(literal_at_exact _ _ _ _).mpr lit]
    · simp [selectLiteralMember,read,ReadableLiteralRole] at role ⊢
      simp [role,none,bod,(literal_at_exact _ _ _ _).mpr lit]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
