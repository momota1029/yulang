import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Decision654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

def relocatedToken (b : Block) (off : Nat) (s : Site) : FileSite :=
  {b.origin with lo := b.origin.lo + (s.lo-off), hi := b.origin.lo + (s.hi-off)}

def tokenInside (p : PreludePacket) (origin : I122.Origin) (d : KeptDecl) : Prop :=
  rowAt p.source origin.row ≤ origin.site.lo ∧ origin.site.lo < origin.site.hi ∧
  origin.site.hi ≤ rowAt p.source origin.row + d.decl.emit.utf8ByteSize

instance (p : PreludePacket) (origin : I122.Origin) (d : KeptDecl) :
    Decidable (tokenInside p origin d) := by unfold tokenInside; infer_instance

/-- A legacy normalized position is not itself good original provenance.
Recompute its offset relative to the attested original declaration and
verify the resulting token against the actual original bytes. -/
def relocatePreludeToken (files : List OriginalFile) (p : PreludePacket)
    (origin : I122.Origin) (text : String) : Option FileSite := do
  let d ← p.lexical[origin.row]?
  if tokenInside p origin d then
    certifySlice files (relocatedToken d.original (rowAt p.source origin.row) origin.site) text
  else none

def PreludeTokenWritten (files : List OriginalFile) (p : PreludePacket)
    (origin : I122.Origin) (text : String) (s : FileSite) : Prop :=
  ∃ d, p.lexical[origin.row]? = some d ∧ tokenInside p origin d ∧
    s = relocatedToken d.original (rowAt p.source origin.row) origin.site ∧
    WindowInOriginal files text.toUTF8 s

theorem relocate_prelude_token_exact (files : List OriginalFile) (p : PreludePacket)
    (origin : I122.Origin) (text : String) (s : FileSite) :
    relocatePreludeToken files p origin text = some s ↔ PreludeTokenWritten files p origin text s := by
  constructor
  · intro read
    unfold relocatePreludeToken at read
    obtain ⟨d,row,rd⟩ := Option.bind_eq_some_iff.mp read
    split at rd
    · rename_i inside
      obtain ⟨eq,bytes⟩ := (certify_original_exact _ _ _ _).mp rd
      exact ⟨d,row,inside,eq,bytes⟩
    · contradiction
  · rintro ⟨d,row,inside,eq,bytes⟩
    have rd := (certify_original_exact _ _ _ _).mpr ⟨eq,bytes⟩
    simp [relocatePreludeToken,row,inside,rd]

def groundWhereScope (w : WhereAt) (seed slot expect : String) : Scope :=
  ⟨seed,w.clause.role,some (slot,.named expect)⟩

structure GroundWhereRequest where
  seed : String
  slot : String
  expect : String
  deriving DecidableEq, Repr

def readGroundWhereRequest (w : WhereAt) : Option GroundWhereRequest :=
  match w.clause.args,w.clause.named with
  | [.nominal seed],some (slot,.named expect) => some ⟨seed,slot,expect⟩
  | _,_ => none

def GroundWhereRequestWritten (w : WhereAt) (r : GroundWhereRequest) : Prop :=
  w.clause.args = [.nominal r.seed] ∧ w.clause.named = some (r.slot,.named r.expect)

theorem ground_where_request_exact (w : WhereAt) (r : GroundWhereRequest) :
    readGroundWhereRequest w = some r ↔ GroundWhereRequestWritten w r := by
  constructor
  · intro h
    unfold readGroundWhereRequest at h
    split at h
    · rename_i seed slot expect ba bn
      cases Option.some.inj h
      exact ⟨ba,bn⟩
    · contradiction
  · rintro ⟨a,n⟩
    simp [readGroundWhereRequest,a,n]

structure GroundWhereLeaf654 where
  request : GroundWhereRequest
  child : GroundChild
  implBlock : Block
  roleBlock : Block
  typeAt : FileSite
  bodyAt : FileSite
  deriving DecidableEq, Repr

/-- Solve a closed unary named-output clause after election. An absent
or different output erases this *materialization*, never the candidate.
The active source is the same original producer prelude. -/
def readGroundWhereLeaf (files : List OriginalFile) (p : PreludePacket) (w : WhereAt) :
    Option GroundWhereLeaf654 := do
  let _ ← certifySlice files w.span w.clause.emit
  let r ← readGroundWhereRequest w
  let _ ← getEnum p.source r.seed
  let b ← groundChild p.source r.seed (groundWhereScope w r.seed r.slot r.expect)
  if b.ty.nominal = r.expect then
    let i ← p.lexical[b.seat]?
    let j ← p.lexical[b.holder]?
    let ty ← relocatePreludeToken files p b.ty.origin b.ty.nominal
    let body ← relocatePreludeToken files p b.body.origin (Body.string b.body.text).emit
    return ⟨r,b,i.original,j.original,ty,body⟩
  else none

def GroundWhereLeafWritten (files : List OriginalFile) (p : PreludePacket) (w : WhereAt)
    (out : GroundWhereLeaf654) : Prop :=
  WindowInOriginal files w.clause.emit.toUTF8 w.span ∧ GroundWhereRequestWritten w out.request ∧
  (∃ tag row, EnumWritten p.source out.request.seed tag row) ∧
  (∃ x, LeafWritten p.source out.request.seed
      (groundWhereScope w out.request.seed out.request.slot out.request.expect) x ∧
      ExactChild p.source out.request.seed
        (groundWhereScope w out.request.seed out.request.slot out.request.expect) x out.child) ∧
  out.child.ty.nominal = out.request.expect ∧
  (∃ i j, p.lexical[out.child.seat]? = some i ∧ p.lexical[out.child.holder]? = some j ∧
      out.implBlock = i.original ∧ out.roleBlock = j.original) ∧
  PreludeTokenWritten files p out.child.ty.origin out.child.ty.nominal out.typeAt ∧
  PreludeTokenWritten files p out.child.body.origin (Body.string out.child.body.text).emit out.bodyAt

theorem ground_where_leaf_exact (files : List OriginalFile) (p : PreludePacket) (w : WhereAt)
    (out : GroundWhereLeaf654) :
    readGroundWhereLeaf files p w = some out ↔ GroundWhereLeafWritten files p w out := by
  constructor
  · intro rd
    unfold readGroundWhereLeaf at rd
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨s,slice,r,request,⟨idx,tag⟩,atom,b,child,rest⟩ := rd
    split at rest
    · rename_i okType
      obtain ⟨i,ii,j,jj,ty,tyRead,body,bodyRead,actual⟩ := by
        simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using rest
      cases Option.some.inj actual
      exact ⟨((certify_original_exact _ _ _ _).mp slice).1 ▸
          ((certify_original_exact _ _ _ _).mp slice).2,
        (ground_where_request_exact _ _).mp request,⟨tag,idx,(enum_lookup_iff _ _ _ _).mp atom⟩,
        actual_child_has_authored_origin child,okType,⟨i,j,ii,jj,rfl,rfl⟩,
        (relocate_prelude_token_exact _ _ _ _ _).mp tyRead,
        (relocate_prelude_token_exact _ _ _ _ _).mp bodyRead⟩
    · contradiction
  · rintro ⟨bytes,request,⟨tag,idx,atom⟩,⟨x,leaf,exactOut⟩,matchName,
      ⟨i,j,ii,jj,oldI,oldJ⟩,typeAt,bodyAt⟩
    have cert := (certify_original_exact _ _ _ _).mpr ⟨rfl,bytes⟩
    have rr := (ground_where_request_exact _ _).mpr request
    have en := (enum_lookup_iff _ _ _ _).mpr atom
    obtain ⟨b,br,exactB⟩ := authored_child_replays leaf
    have same := original_child_unique _ _ _ _ _ _ exactB exactOut
    have child := same ▸ br
    have rt := (relocate_prelude_token_exact _ _ _ _ _).mpr typeAt
    have rb := (relocate_prelude_token_exact _ _ _ _ _).mpr bodyAt
    cases out
    dsimp only at *
    rw [matchName] at rt
    simp [readGroundWhereLeaf,cert,rr,en,child,ii,jj,rt,rb,matchName,oldI,oldJ]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
