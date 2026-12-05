import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Boundary654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

/-- A checked lexical-token interval in any retained declaration transports
without re-selection to a unique byte interval of the actual loaded entry. -/
theorem prelude_token_total (files : List OriginalFile) (q : OriginalOccurrence)
    (p : PreludePacket) (pre : PreludeOriginWritten files q p)
    (origin : I122.Origin) (d : KeptDecl) (t : String)
    (loc : p.lexical[origin.row]? = some d) (inside : tokenInside p origin d)
    (token : d.decl.emit.toUTF8.extract
      (origin.site.lo-rowAt p.source origin.row) (origin.site.hi-rowAt p.source origin.row) =
      t.toUTF8) :
    PreludeTokenWritten files p origin t
      (relocatedToken d.original (rowAt p.source origin.row) origin.site) := by
  obtain ⟨f,uniqueFile,original,declBytes,_⟩ := actual_prelude_decl_original files q p pre _ d loc
  have fmem : f ∈ files.filter (fun x => x.path == q.path) := by simp [uniqueFile]
  have fp : f.path = q.path := beq_iff_eq.mp (List.mem_filter.mp fmem).2
  obtain ⟨path,_,fileBound,_⟩ := original
  obtain ⟨start,nonempty,stop⟩ := inside
  have sz := congrArg ByteArray.size declBytes
  rw [ByteArray.size_extract, Nat.min_eq_left fileBound] at sz
  change d.original.origin.hi - d.original.origin.lo = d.decl.emit.utf8ByteSize at sz
  have endWithin : d.original.origin.lo + (origin.site.hi - rowAt p.source origin.row) ≤
      d.original.origin.hi := by omega
  refine ⟨d,loc,⟨start,nonempty,stop⟩,rfl, f, ?_, ?_, ?_, ?_⟩
  · simpa only [relocatedToken, path, fp] using uniqueFile
  · dsimp only [relocatedToken]
    omega
  · exact Nat.le_trans endWithin fileBound
  · rw [← declBytes, ByteArray.extract_extract, Nat.min_eq_left endWithin] at token
    exact token

/-- Byte length, not codepoint count, of the actual newline-separated
lines strictly preceding a selected source token. -/
private def terminatedLines (l : List String) : String :=
  match l with
  | [] => ""
  | x :: xs => x ++ "\n" ++ terminatedLines xs

private theorem terminated_size (l : List String) :
    (terminatedLines l).utf8ByteSize = I122.linesBytes l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [terminatedLines, String.utf8ByteSize_append, ih, I122.linesBytes, List.map_cons,
      List.sum_cons]
    rfl

private theorem intercalate_selected (l r : List String) (line : String) :
    "\n".intercalate (l ++ line :: r) =
      terminatedLines l ++ "\n".intercalate (line :: r) := by
  induction l with
  | nil => simp [terminatedLines]
  | cons x xs ih =>
    cases xs with
    | nil => simp [terminatedLines, String.intercalate_cons_cons]
    | cons y ys =>
      have step : "\n".intercalate (y :: (ys ++ line :: r)) =
          terminatedLines (y :: ys) ++ "\n".intercalate (line :: r) := ih
      simp only [List.cons_append, String.intercalate_cons_cons (t := x), step, terminatedLines,
        String.append_assoc]

private theorem selected_line_normal (l r : List String) (pref t : String) :
    ∃ tail, "\n".intercalate (l ++ (pref ++ t) :: r) =
      (terminatedLines l ++ pref) ++ (t ++ tail) := by
  rw [intercalate_selected]
  cases r with
  | nil => exact ⟨"", by simp [String.append_assoc]⟩
  | cons x xs =>
    exact ⟨"\n" ++ "\n".intercalate (x :: xs), by
      rw [String.intercalate_cons_cons]; simp only [String.append_assoc]⟩

private theorem lexical_part (p : PreludePacket) (i : Nat) (d : KeptDecl) (l r : List String)
    (pref t : String) (deflt : Bool)
    (render : d.decl.emit = "\n".intercalate (l ++ (pref ++ t) :: r))
    (nonzero : 0 < t.utf8ByteSize) :
    let origin : I122.Origin := ⟨i,partSite (rowAt p.source i) l pref t,deflt⟩
    tokenInside p origin d ∧ d.decl.emit.toUTF8.extract
      (origin.site.lo-rowAt p.source origin.row) (origin.site.hi-rowAt p.source origin.row) =
      t.toUTF8 := by
  obtain ⟨tail,spell⟩ := selected_line_normal l r pref t
  simp only [tokenInside, partSite, I122.slice]
  have e := render.trans spell
  have sizeEq := congrArg String.utf8ByteSize e
  simp only [String.utf8ByteSize_append, terminated_size] at sizeEq
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  have lo : rowAt p.source i + I122.linesBytes l + pref.utf8ByteSize - rowAt p.source i =
      (terminatedLines l ++ pref).toUTF8.size := by
    change _ = (terminatedLines l ++ pref).utf8ByteSize
    rw [String.utf8ByteSize_append, terminated_size]
    omega
  have hi : rowAt p.source i + I122.linesBytes l + pref.utf8ByteSize + t.utf8ByteSize -
      rowAt p.source i = (terminatedLines l ++ pref).toUTF8.size + t.toUTF8.size := by
    change _ = (terminatedLines l ++ pref).utf8ByteSize + t.utf8ByteSize
    rw [String.utf8ByteSize_append, terminated_size]
    omega
  rw [lo,hi,e]
  change (((terminatedLines l ++ pref) ++ (t ++ tail)).toByteArray).extract _ _ = t.toByteArray
  rw [String.toByteArray_append (s := terminatedLines l ++ pref),
    String.toByteArray_append (s := t)]
  change ((terminatedLines l ++ pref).toByteArray ++ (t.toByteArray ++ tail.toByteArray)).extract
    ((terminatedLines l ++ pref).toByteArray.size + 0)
    ((terminatedLines l ++ pref).toByteArray.size + t.toByteArray.size) = t.toByteArray
  rw [ByteArray.extract_append_size_add, ByteArray.extract_append_eq_left rfl]

private theorem prelude_lookup {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p) {i : Nat} {x : Decl629}
    (loc : p.source.decls[i]? = some x) :
    ∃ d, p.lexical[i]? = some d ∧ d.decl = x ∧ parseDecl629 d.original.text = some x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,_⟩ := pre
  have normalized : (p.lexical[i]?).map (·.decl) = some x := by
    simpa [src] using loc
  cases found : p.lexical[i]? with
  | none => simp [found] at normalized
  | some d =>
    have eq : d.decl = x := by simpa [found] using normalized
    obtain ⟨idx,e⟩ := List.getElem?_eq_some_iff.mp found
    obtain ⟨_,rd,_⟩ := retained_prelude_block inv d (e ▸ List.getElem_mem idx)
    exact ⟨d,rfl,eq,eq ▸ rd⟩

private theorem raw_enum_name_pos (s n t : String) (h : I122.parseDecl s = some (.enum n t)) :
    0 < n.utf8ByteSize := by
  unfold I122.parseDecl at h
  cases ps : splitAll s "\n" with
  | nil => simp [ps] at h
  | cons hd tail =>
    simp only [ps] at h
    split at h
    · obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp h
      cases bad
    · split at h
      · obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp h
        cases bad
      · split at h
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨u,_,⟨vn,vt⟩,_,k,hk,l,_,res⟩ := h
          have nameEq : k = n := by cases res; rfl
          rw [← nameEq]
          apply Nat.pos_of_ne_zero
          intro empty
          have e := String.utf8ByteSize_eq_zero_iff.mp empty
          rw [e] at hk
          unfold ident at hk
          split at hk
          · rename_i valid
            have same : vn = "" := Option.some.inj hk
            rw [same] at valid
            contradiction
          · contradiction
        · contradiction

private theorem enum_name_pos (s n t : String) (h : parseDecl629 s = some (.enum n t)) :
    0 < n.utf8ByteSize := by
  unfold parseDecl629 at h
  cases ps : splitAll s "\n" with
  | nil => simp [ps] at h
  | cons hd tail =>
    simp only [ps] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · have raw : ∃ v, I122.parseDecl s = some v ∧
            (match v with | .enum n t => some (.enum n t : Decl629) | _ => none) =
              some (.enum n t) := Option.bind_eq_some_iff.mp h
        obtain ⟨v,rd,eq⟩ := raw
        cases v <;> try contradiction
        rename_i vname vtag
        have en : (.enum vname vtag : Decl629) = .enum n t := Option.some.inj eq
        cases en
        exact raw_enum_name_pos _ _ _ rd

/-- A leaf's selected method body is located in the actual impl or the
actual role, according to the original override/default distinction. -/
theorem retained_body_total {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p) {ii ri : Nat}
    {r : Role629} {d : Impl629} {v : I122.BodyEvidence}
    (implAt : p.source.decls[ii]? = some (.impl d))
    (roleAt : p.source.decls[ri]? = some (.role r))
    (body : BodyWritten p.source ii ri r d v) :
    ∃ s, PreludeTokenWritten files p v.origin (Body.string v.text).emit s := by
  have pos : 0 < (Body.string v.text).emit.utf8ByteSize := by
    simp only [Body.emit,String.utf8ByteSize_append]
    have one : "\"".utf8ByteSize = 1 := rfl
    omega
  rcases body.2.2 with ⟨own,origin⟩ | ⟨_,deflt,origin⟩
  · obtain ⟨kept,loc,kind,_⟩ := prelude_lookup pre implAt
    let prev := [d.header] ++ d.scopes.map Scope.emit ++ d.outputs.map outLine
    have rendered : kept.decl.emit =
        "\n".intercalate (prev ++ [bodyPrefix r.method ++ (Body.string v.text).emit]) := by
      simp [kind,Decl629.emit,Impl629.lines,own,bodyLine,prev]
    rw [origin]
    have h := lexical_part p ii kept prev [] (bodyPrefix r.method) (Body.string v.text).emit
      false rendered pos
    exact ⟨_,prelude_token_total files q p pre _ kept _ loc h.1 h.2⟩
  · obtain ⟨kept,loc,kind,_⟩ := prelude_lookup pre roleAt
    let prev := [r.header] ++ r.types.map typeLine ++ [r.signature]
    have rendered : kept.decl.emit =
        "\n".intercalate (prev ++ [bodyPrefix r.method ++ (Body.string v.text).emit]) := by
      simp [kind,Decl629.emit,Role629.lines,deflt,bodyLine,prev]
    rw [origin]
    have h := lexical_part p ri kept prev [] (bodyPrefix r.method) (Body.string v.text).emit
      true rendered pos
    exact ⟨_,prelude_token_total files q p pre _ kept _ loc h.1 h.2⟩

/-- The lexical type target travels independently of the selected method
literal. The lexical split handles both explicit and default type RHSs. -/
theorem retained_type_total {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p) {ii ri : Nat}
    {r : Role629} {d : Impl629} {n : String} {v : I122.TypeEvidence}
    (implAt : p.source.decls[ii]? = some (.impl d))
    (roleAt : p.source.decls[ri]? = some (.role r))
    (written : TypeWritten p.source ii ri r d n v) :
    ∃ s, PreludeTokenWritten files p v.origin v.nominal s := by
  obtain ⟨nameDecl,_,_,raw⟩ := prelude_lookup pre written.2.1
  have pos := enum_name_pos nameDecl.original.text v.nominal v.tag raw
  obtain ⟨k,df,member,_,mode⟩ := written.1
  rcases mode with ⟨outputs,origin⟩ | ⟨_,deflt,origin⟩
  · obtain ⟨kept,loc,kind,_⟩ := prelude_lookup pre implAt
    let prev := [d.header] ++ d.scopes.map Scope.emit
    let rest := d.body.toList.map bodyLine
    have rendered : kept.decl.emit =
        "\n".intercalate (prev ++ (I122.assocPrefix n ++ v.nominal) :: rest) := by
      simp [kind,Decl629.emit,Impl629.lines,outputs,prev,rest,outLine,Rhs629.emit,Rhs.emit]
    rw [origin]
    simp only [rhsSite,List.take_zero,List.map_nil,List.append_nil,Rhs629.emit,Rhs.emit]
    have h := lexical_part p ii kept prev rest (I122.assocPrefix n) v.nominal false rendered pos
    exact ⟨_,prelude_token_total files q p pre _ kept _ loc h.1 h.2⟩
  · obtain ⟨kept,loc,kind,_⟩ := prelude_lookup pre roleAt
    have nth := member.1
    rw [deflt] at nth
    obtain ⟨bound,item⟩ := List.getElem?_eq_some_iff.mp nth
    have split := List.take_append_drop k r.types
    rw [List.drop_eq_getElem_cons bound,item] at split
    have unroll : r.types.map typeLine =
        (r.types.take k).map typeLine ++ typeLine (n,some v.nominal) ::
          (r.types.drop (k+1)).map typeLine := by
      rw [← List.map_cons,← List.map_append,split]
    let prev := [r.header] ++ (r.types.take k).map typeLine
    let rest := (r.types.drop (k+1)).map typeLine ++ [r.signature] ++ r.defaultBody.toList.map bodyLine
    have rendered : kept.decl.emit =
        "\n".intercalate (prev ++ (I122.assocPrefix n ++ v.nominal) :: rest) := by
      simp only [kind,Decl629.emit,Role629.lines,unroll,prev,rest,
        List.append_assoc,List.cons_append,typeLine,I122.assocPrefix,Option.elim_some,String.append_assoc]
    rw [origin]
    have h := lexical_part p ri kept prev rest (I122.assocPrefix n) v.nominal true rendered pos
    exact ⟨_,prelude_token_total files q p pre _ kept _ loc h.1 h.2⟩

structure ChildTokens654 where
  typeAt : FileSite
  bodyAt : FileSite
  deriving DecidableEq, Repr

structure ReleaseTokens654 where
  left : ChildTokens654
  right : ChildTokens654
  deriving DecidableEq, Repr

def readChildTokens (files : List OriginalFile) (p : PreludePacket) (b : GroundChild) :
    Option ChildTokens654 := do
  let t ← relocatePreludeToken files p b.ty.origin b.ty.nominal
  let u ← relocatePreludeToken files p b.body.origin (Body.string b.body.text).emit
  return ⟨t,u⟩

def ChildTokensWritten (files : List OriginalFile) (p : PreludePacket) (b : GroundChild)
    (tokens : ChildTokens654) : Prop :=
  PreludeTokenWritten files p b.ty.origin b.ty.nominal tokens.typeAt ∧
  PreludeTokenWritten files p b.body.origin (Body.string b.body.text).emit tokens.bodyAt

theorem read_child_tokens_exact (files : List OriginalFile) (p : PreludePacket) (b : GroundChild)
    (tokens : ChildTokens654) :
    readChildTokens files p b = some tokens ↔ ChildTokensWritten files p b tokens := by
  constructor
  · intro rd
    simp only [readChildTokens,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨t,ht,u,hu,e⟩ := rd
    cases Option.some.inj e
    exact ⟨(relocate_prelude_token_exact _ _ _ _ _).mp ht,
      (relocate_prelude_token_exact _ _ _ _ _).mp hu⟩
  · rintro ⟨t,u⟩
    have ht := (relocate_prelude_token_exact _ _ _ _ _).mpr t
    have hu := (relocate_prelude_token_exact _ _ _ _ _).mpr u
    cases tokens
    simp [readChildTokens,ht,hu]

theorem retained_child_tokens_total {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p)
    {seed : String} {w : Scope} {x : I123.LeafOrigin} {b : GroundChild}
    (leaf : LeafWritten p.source seed w x) (exactChild : ExactChild p.source seed w x b) :
    ∃ tokens, ChildTokensWritten files p b tokens := by
  obtain ⟨_,_,im,ro,_,_,tp,bd⟩ := leaf
  obtain ⟨_,_,_,_,tyEq,bdEq⟩ := exactChild
  obtain ⟨t,ht⟩ := retained_type_total pre im ro.1 tp
  obtain ⟨u,hu⟩ := retained_body_total pre im ro.1 bd
  exact ⟨⟨t,u⟩, by simpa only [ChildTokensWritten,tyEq,bdEq] using And.intro ht hu⟩

/-- A non-electing read. It cannot remove, install, or replay any
candidate and is applied only to a checked retained producer packet. -/
def readReleaseTokens (files : List OriginalFile) (p : PreludePacket) : Option ReleaseTokens654 := do
  let left ← readChildTokens files p p.release.left
  let right ← readChildTokens files p p.release.right
  return ⟨left,right⟩

def ReleaseTokensWritten (files : List OriginalFile) (p : PreludePacket)
    (tokens : ReleaseTokens654) : Prop :=
  ChildTokensWritten files p p.release.left tokens.left ∧
  ChildTokensWritten files p p.release.right tokens.right

theorem read_release_tokens_exact (files : List OriginalFile) (p : PreludePacket)
    (tokens : ReleaseTokens654) :
    readReleaseTokens files p = some tokens ↔ ReleaseTokensWritten files p tokens := by
  constructor
  · intro rd
    simp only [readReleaseTokens,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨a,ha,b,hb,e⟩ := rd
    cases Option.some.inj e
    exact ⟨(read_child_tokens_exact _ _ _ _).mp ha,(read_child_tokens_exact _ _ _ _).mp hb⟩
  · rintro ⟨a,b⟩
    have ha := (read_child_tokens_exact _ _ _ _).mpr a
    have hb := (read_child_tokens_exact _ _ _ _).mpr b
    cases tokens
    simp [readReleaseTokens,ha,hb]

/-- Successful original producer attestation always supplies all four
physical token windows, including late role defaults and explicit impl
overrides. The proof starts from independent old release evidence. -/
theorem original_release_tokens_total {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p) :
    ∃ tokens, readReleaseTokens files p = some tokens ∧ ReleaseTokensWritten files p tokens := by
  have preCopy := pre
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,x,producer,release,_,_,_⟩ := pre
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,left,right,_,_,_⟩ := producer
  obtain ⟨_,_,_,_,_,releaseLeft,releaseRight,_,_,_,_,_,_,_⟩ := release
  obtain ⟨a,ha⟩ := retained_child_tokens_total preCopy left releaseLeft
  obtain ⟨b,hb⟩ := retained_child_tokens_total preCopy right releaseRight
  exact ⟨⟨a,b⟩,(read_release_tokens_exact _ _ _).mpr ⟨ha,hb⟩,⟨ha,hb⟩⟩

/-- Every readback of a checked retained producer has these exact
file-qualified windows; there is neither a second answer nor a reason
to rerun or filter the earlier row election. -/
theorem original_release_tokens_unique {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p) :
    ∃ tokens, ReleaseTokensWritten files p tokens ∧
      ∀ other, ReleaseTokensWritten files p other → other = tokens := by
  obtain ⟨tokens,rd,origin⟩ := original_release_tokens_total pre
  refine ⟨tokens,origin,fun other actual => ?_⟩
  exact Option.some.inj (((read_release_tokens_exact _ _ _).mpr actual).symm.trans rd)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
