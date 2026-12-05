import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Anchors654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

structure OriginalOutput654 where
  member : String
  nominal : String
  site : FileSite
  defaulted : Bool
  deriving DecidableEq, Repr

def typeDefaultSite (b : Block) (slot nominal : String) : FileSite :=
  tokenSite b (((splitAll b.text "\n").headD "") ++ "\n" ++ I122.assocPrefix slot) nominal

def implNominalSite (b : Block) (hd : String) (ls : List String) (slot nominal : String) : FileSite :=
  tokenSite b (String.intercalate "\n" (hd::wherePrefix ls) ++ "\n" ++ I122.assocPrefix slot) nominal

def expectedTypeLine (slot nominal : String) : String :=
  outLine (slot,.ordinary (.named nominal))

def readImplNominalOut (line : String) : Option (String × String) := do
  let (slot,rhs) ← parseOut line
  let .ordinary (.named nominal) := rhs | none
  if line = expectedTypeLine slot nominal then some (slot,nominal) else none

/-- Materialize an original non-projection type member. No source
declaration is changed in order to give a missing output a type. -/
def readOriginalOutput (files : List OriginalFile) (role impl : Block)
    (slot : String) (dflt : Option String) : Option OriginalOutput654 := do
  let hd::ls := splitAll impl.text "\n" | none
  match outputPrefix ls with
  | [] => do
    let n ← dflt
    let atSite ← certifySlice files (typeDefaultSite role slot n) n
    return ⟨slot,n,atSite,true⟩
  | [line] => do
    let (m,n) ← readImplNominalOut line
    if m = slot then
      let atSite ← certifySlice files (implNominalSite impl hd ls slot n) n
      return ⟨slot,n,atSite,false⟩
    else none
  | _ => none

def OriginalOutputWritten (files : List OriginalFile) (role impl : Block)
    (slot : String) (dflt : Option String) (o : OriginalOutput654) : Prop :=
  o.member = slot ∧ WindowInOriginal files o.nominal.toUTF8 o.site ∧
  ∃ hd ls, splitAll impl.text "\n" = hd::ls ∧
    ((outputPrefix ls = [] ∧ dflt = some o.nominal ∧ o.defaulted = true ∧
        o.site = typeDefaultSite role slot o.nominal) ∨
      (∃ line, outputPrefix ls = [line] ∧ readImplNominalOut line = some (slot,o.nominal) ∧
        o.defaulted = false ∧ o.site = implNominalSite impl hd ls slot o.nominal))

theorem original_output_exact (files : List OriginalFile) (role impl : Block)
    (slot : String) (dflt : Option String) (o : OriginalOutput654) :
    readOriginalOutput files role impl slot dflt = some o ↔
      OriginalOutputWritten files role impl slot dflt o := by
  constructor
  · intro found
    unfold readOriginalOutput at found
    split at found
    next hd ls source =>
      split at found
      next absent =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
        obtain ⟨n,d,atSite,tok,same⟩ := found
        cases Option.some.inj same
        obtain ⟨loc,bytes⟩ := (certify_original_exact _ _ _ _).mp tok
        exact ⟨rfl,bytes,hd,ls,source,Or.inl ⟨absent,d,rfl,loc⟩⟩
      next line only =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
        obtain ⟨⟨m,n⟩,out,rest⟩ := found
        dsimp only at rest
        split at rest
        · rename_i this
          obtain ⟨atSite,tok,same⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj same
          obtain ⟨loc,bytes⟩ := (certify_original_exact _ _ _ _).mp tok
          exact ⟨rfl,bytes,hd,ls,source,Or.inr ⟨line,only,this ▸ out,rfl,loc⟩⟩
        · contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨member,bytes,hd,ls,source,variant⟩
    rcases variant with ⟨empty,isDefault,d,loc⟩ | ⟨line,one,emit,d,loc⟩
    · have rd := (certify_original_exact files _ _ _).mpr ⟨loc,bytes⟩
      cases o
      dsimp only at *
      simp [readOriginalOutput,source,empty,isDefault,rd,member,d]
    · have rd := (certify_original_exact files _ _ _).mpr ⟨loc,bytes⟩
      cases o
      dsimp only at *
      simp [readOriginalOutput,source,one,emit,rd,member,d]

/-- The constructor at this already written method-name window is kept
only if its entire token and following newline match the expected
single-tag enum constructor. No proper prefix can stand in for the body. -/
def termAtMethod (n : NameWindow) (b : Body) : FileSite :=
  let lo := (separatorSite n).hi
  {n.site with lo,hi := lo + b.emit.utf8ByteSize}

def termLineWindow (n : NameWindow) (b : Body) : FileSite :=
  { termAtMethod n b with hi := (termAtMethod n b).hi+1 }

def readTermAt (files : List OriginalFile) (n : NameWindow) (b : Body) : Option FileSite := do
  let _ ← certifySlice files n.site n.name
  let _ ← certifySlice files (separatorSite n) literalSeparator
  let _ ← certifySlice files (termLineWindow n b) (b.emit ++ "\n")
  certifySlice files (termAtMethod n b) b.emit

def OriginalTermAt (files : List OriginalFile) (n : NameWindow) (b : Body) (s : FileSite) : Prop :=
  WindowInOriginal files n.name.toUTF8 n.site ∧
    WindowInOriginal files literalSeparator.toUTF8 (separatorSite n) ∧
    WindowInOriginal files (b.emit ++ "\n").toUTF8 (termLineWindow n b) ∧
    s = termAtMethod n b ∧ WindowInOriginal files b.emit.toUTF8 s

theorem term_at_exact (files : List OriginalFile) (n : NameWindow) (b : Body) (s : FileSite) :
    readTermAt files n b = some s ↔ OriginalTermAt files n b s := by
  constructor
  · intro h
    unfold readTermAt at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨n',hn,sp,hsp,line,hl,out⟩ := h
    obtain ⟨a,b0⟩ := (certify_original_exact _ _ _ _).mp hn
    obtain ⟨e,c⟩ := (certify_original_exact _ _ _ _).mp hsp
    obtain ⟨j,k⟩ := (certify_original_exact _ _ _ _).mp hl
    exact ⟨a ▸ b0,e ▸ c,j ▸ k,(certify_original_exact _ _ _ _).mp out⟩
  · rintro ⟨a,b0,c,eq,content⟩
    have r1 := (certify_original_exact files _ _ _).mpr ⟨rfl,a⟩
    have r2 := (certify_original_exact files _ _ _).mpr ⟨rfl,b0⟩
    have r3 := (certify_original_exact files _ _ _).mpr ⟨rfl,c⟩
    have r4 := (certify_original_exact files _ _ _).mpr ⟨eq,content⟩
    simp [readTermAt,r1,r2,r3,r4]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
