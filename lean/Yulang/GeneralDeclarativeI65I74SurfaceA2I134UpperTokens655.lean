import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperSealed655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I133

/-- Genuine prefix release without supposing a recursive consumer read.
The frontier and callback row may be checked separately. -/
def UpperOrigin655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : UpperProducer655) : Prop :=
  ∃ e t x, EntryReadWritten files q.path e ∧ UpperProducerWritten655 e t x p

theorem upper_retained_prelude_block655 {x bs ks} (read : UpperPreludeWritten655 x bs ks)
    (k : KeptDecl) (m : k ∈ ks) :
    k.original ∈ bs ∧ parseDecl629 k.original.text = some k.decl ∧ k.decl.emit = k.original.text := by
  induction read with
  | nil => simp at m
  | skip _ _ ih =>
    obtain ⟨block,decl,spelling⟩ := ih m
    exact ⟨List.mem_cons_of_mem _ block,decl,spelling⟩
  | keep _ rd spelling _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨List.mem_cons_self,rd,spelling⟩
    · obtain ⟨block,decl,emit⟩ := ih m
      exact ⟨List.mem_cons_of_mem _ block,decl,emit⟩

theorem actual_upper_prelude_decl655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : UpperProducer655) (known : UpperOrigin655 files q p) (i : Nat) (k : KeptDecl)
    (loc : p.lexical[i]? = some k) :
    ∃ f, files.filter (fun fp => fp.path == q.path) = [f] ∧
      IsOriginalBlock f k.original ∧
      f.bytes.extract k.original.origin.lo k.original.origin.hi = k.decl.emit.toUTF8 ∧
      p.source.decls[i]? = some k.decl := by
  obtain ⟨r,t,x,entry,prod⟩ := known
  obtain ⟨⟨stub,_,sourceEq⟩,inventory,_⟩ := prod
  have seen : k ∈ p.lexical := by
    obtain ⟨idx,h⟩ := List.getElem?_eq_some_iff.mp loc
    exact h ▸ List.getElem_mem idx
  obtain ⟨inPrefix,_,emit⟩ := upper_retained_prelude_block655 inventory k seen
  have inCore : k.original ∈ r.core := by
    unfold prefixBeforeRelease at inPrefix
    exact (List.dropLast_sublist r.core).subset ((List.dropLast_sublist r.core.dropLast).subset inPrefix)
  obtain ⟨_,funiq,⟨bs,blocks,_,core⟩,_,_,_⟩ := entry
  have raw : k.original ∈ bs := List.mem_of_mem_drop (core ▸ inCore)
  obtain ⟨_,_,_,_,_,_,_,_,windows⟩ := blocks
  have window := windows _ raw
  refine ⟨r.file,funiq,window,window.2.2.2.trans (congrArg String.toUTF8 emit.symm),?_⟩
  simp [sourceEq,producerView655,loc]


def upperTokenInside655 (p : UpperProducer655) (origin : I122.Origin) (d : KeptDecl) : Prop :=
  rowAt p.source origin.row ≤ origin.site.lo ∧ origin.site.lo < origin.site.hi ∧
  origin.site.hi ≤ rowAt p.source origin.row + d.decl.emit.utf8ByteSize

instance (p : UpperProducer655) (origin : I122.Origin) (d : KeptDecl) :
    Decidable (upperTokenInside655 p origin d) := by unfold upperTokenInside655; infer_instance

/-- A legacy normalized position is not itself good original provenance.
Recompute its offset relative to the attested original declaration and
verify the resulting token against the actual original bytes. -/
def relocateUpperToken655 (files : List OriginalFile) (p : UpperProducer655)
    (origin : I122.Origin) (text : String) : Option FileSite := do
  let d ← p.lexical[origin.row]?
  if upperTokenInside655 p origin d then
    certifySlice files (C654.relocatedToken d.original (rowAt p.source origin.row) origin.site) text
  else none

def UpperTokenWritten655 (files : List OriginalFile) (p : UpperProducer655)
    (origin : I122.Origin) (text : String) (s : FileSite) : Prop :=
  ∃ d, p.lexical[origin.row]? = some d ∧ upperTokenInside655 p origin d ∧
    s = C654.relocatedToken d.original (rowAt p.source origin.row) origin.site ∧
    WindowInOriginal files text.toUTF8 s

theorem relocate_upper_token_exact655 (files : List OriginalFile) (p : UpperProducer655)
    (origin : I122.Origin) (text : String) (s : FileSite) :
    relocateUpperToken655 files p origin text = some s ↔ UpperTokenWritten655 files p origin text s := by
  constructor
  · intro read
    unfold relocateUpperToken655 at read
    obtain ⟨d,row,rd⟩ := Option.bind_eq_some_iff.mp read
    split at rd
    · rename_i inside
      obtain ⟨eq,bytes⟩ := (certify_original_exact _ _ _ _).mp rd
      exact ⟨d,row,inside,eq,bytes⟩
    · contradiction
  · rintro ⟨d,row,inside,eq,bytes⟩
    have rd := (certify_original_exact _ _ _ _).mpr ⟨eq,bytes⟩
    simp [relocateUpperToken655,row,inside,rd]


/-- A checked lexical-token interval in any retained declaration transports
without re-selection to a unique byte interval of the actual loaded entry. -/
theorem upper_prelude_token_total655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : UpperProducer655) (pre : UpperOrigin655 files q p)
    (origin : I122.Origin) (d : KeptDecl) (t : String)
    (loc : p.lexical[origin.row]? = some d) (inside : upperTokenInside655 p origin d)
    (token : d.decl.emit.toUTF8.extract
      (origin.site.lo-rowAt p.source origin.row) (origin.site.hi-rowAt p.source origin.row) =
      t.toUTF8) :
    UpperTokenWritten655 files p origin t
      (C654.relocatedToken d.original (rowAt p.source origin.row) origin.site) := by
  obtain ⟨f,uniqueFile,original,declBytes,_⟩ := actual_upper_prelude_decl655 files q p pre _ d loc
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
  · simpa only [C654.relocatedToken, path, fp] using uniqueFile
  · dsimp only [C654.relocatedToken]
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

private theorem lexical_part (p : UpperProducer655) (i : Nat) (d : KeptDecl) (l r : List String)
    (pref t : String) (deflt : Bool)
    (render : d.decl.emit = "\n".intercalate (l ++ (pref ++ t) :: r))
    (nonzero : 0 < t.utf8ByteSize) :
    let origin : I122.Origin := ⟨i,partSite (rowAt p.source i) l pref t,deflt⟩
    upperTokenInside655 p origin d ∧ d.decl.emit.toUTF8.extract
      (origin.site.lo-rowAt p.source origin.row) (origin.site.hi-rowAt p.source origin.row) =
      t.toUTF8 := by
  obtain ⟨tail,spell⟩ := selected_line_normal l r pref t
  simp only [upperTokenInside655, partSite, I122.slice]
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
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) {i : Nat} {x : Decl629}
    (loc : p.source.decls[i]? = some x) :
    ∃ d, p.lexical[i]? = some d ∧ d.decl = x ∧ parseDecl629 d.original.text = some x := by
  obtain ⟨e,t,rw,_,prod⟩ := pre
  obtain ⟨⟨stub,_,src⟩,inv,_⟩ := prod
  have normalized : (p.lexical[i]?).map (·.decl) = some x := by
    simpa [src,producerView655] using loc
  cases found : p.lexical[i]? with
  | none => simp [found] at normalized
  | some d =>
    have eq : d.decl = x := by simpa [found] using normalized
    obtain ⟨idx,e⟩ := List.getElem?_eq_some_iff.mp found
    obtain ⟨_,rd,_⟩ := upper_retained_prelude_block655 inv d (e ▸ List.getElem_mem idx)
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
theorem upper_retained_body_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) {ii ri : Nat}
    {r : Role629} {d : Impl629} {v : I122.BodyEvidence}
    (implAt : p.source.decls[ii]? = some (.impl d))
    (roleAt : p.source.decls[ri]? = some (.role r))
    (body : BodyWritten p.source ii ri r d v) :
    ∃ s, UpperTokenWritten655 files p v.origin (Body.string v.text).emit s := by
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
    exact ⟨_,upper_prelude_token_total655 files q p pre _ kept _ loc h.1 h.2⟩
  · obtain ⟨kept,loc,kind,_⟩ := prelude_lookup pre roleAt
    let prev := [r.header] ++ r.types.map typeLine ++ [r.signature]
    have rendered : kept.decl.emit =
        "\n".intercalate (prev ++ [bodyPrefix r.method ++ (Body.string v.text).emit]) := by
      simp [kind,Decl629.emit,Role629.lines,deflt,bodyLine,prev]
    rw [origin]
    have h := lexical_part p ri kept prev [] (bodyPrefix r.method) (Body.string v.text).emit
      true rendered pos
    exact ⟨_,upper_prelude_token_total655 files q p pre _ kept _ loc h.1 h.2⟩

/-- The lexical type target travels independently of the selected method
literal. The lexical split handles both explicit and default type RHSs. -/
theorem upper_retained_type_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) {ii ri : Nat}
    {r : Role629} {d : Impl629} {n : String} {v : I122.TypeEvidence}
    (implAt : p.source.decls[ii]? = some (.impl d))
    (roleAt : p.source.decls[ri]? = some (.role r))
    (written : TypeWritten p.source ii ri r d n v) :
    ∃ s, UpperTokenWritten655 files p v.origin v.nominal s := by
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
    exact ⟨_,upper_prelude_token_total655 files q p pre _ kept _ loc h.1 h.2⟩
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
    exact ⟨_,upper_prelude_token_total655 files q p pre _ kept _ loc h.1 h.2⟩

def readUpperChildTokens655 (files : List OriginalFile) (p : UpperProducer655) (b : GroundChild) :
    Option ChildTokens654 := do
  let t ← relocateUpperToken655 files p b.ty.origin b.ty.nominal
  let u ← relocateUpperToken655 files p b.body.origin (Body.string b.body.text).emit
  return ⟨t,u⟩

def UpperChildTokensWritten655 (files : List OriginalFile) (p : UpperProducer655) (b : GroundChild)
    (tokens : ChildTokens654) : Prop :=
  UpperTokenWritten655 files p b.ty.origin b.ty.nominal tokens.typeAt ∧
  UpperTokenWritten655 files p b.body.origin (Body.string b.body.text).emit tokens.bodyAt

theorem upper_child_tokens_exact655 (files : List OriginalFile) (p : UpperProducer655) (b : GroundChild)
    (tokens : ChildTokens654) :
    readUpperChildTokens655 files p b = some tokens ↔ UpperChildTokensWritten655 files p b tokens := by
  constructor
  · intro rd
    simp only [readUpperChildTokens655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨t,ht,u,hu,e⟩ := rd
    cases Option.some.inj e
    exact ⟨(relocate_upper_token_exact655 _ _ _ _ _).mp ht,
      (relocate_upper_token_exact655 _ _ _ _ _).mp hu⟩
  · rintro ⟨t,u⟩
    have ht := (relocate_upper_token_exact655 _ _ _ _ _).mpr t
    have hu := (relocate_upper_token_exact655 _ _ _ _ _).mpr u
    cases tokens
    simp [readUpperChildTokens655,ht,hu]

theorem upper_child_tokens_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p)
    {seed : String} {w : Scope} {x : I123.LeafOrigin} {b : GroundChild}
    (leaf : LeafWritten p.source seed w x) (exactChild : ExactChild p.source seed w x b) :
    ∃ tokens, UpperChildTokensWritten655 files p b tokens := by
  obtain ⟨_,_,im,ro,_,_,tp,bd⟩ := leaf
  obtain ⟨_,_,_,_,tyEq,bdEq⟩ := exactChild
  obtain ⟨t,ht⟩ := upper_retained_type_total655 pre im ro.1 tp
  obtain ⟨u,hu⟩ := upper_retained_body_total655 pre im ro.1 bd
  exact ⟨⟨t,u⟩, by simpa only [UpperChildTokensWritten655,tyEq,bdEq] using And.intro ht hu⟩

/-- A non-electing read. It cannot remove, install, or replay any
candidate and is applied only to a checked retained producer packet. -/
def readUpperReleaseTokens655 (files : List OriginalFile) (p : UpperProducer655) : Option ReleaseTokens654 := do
  let left ← readUpperChildTokens655 files p p.release.left
  let right ← readUpperChildTokens655 files p p.release.right
  return ⟨left,right⟩

def UpperReleaseTokensWritten655 (files : List OriginalFile) (p : UpperProducer655)
    (tokens : ReleaseTokens654) : Prop :=
  UpperChildTokensWritten655 files p p.release.left tokens.left ∧
  UpperChildTokensWritten655 files p p.release.right tokens.right

theorem upper_release_tokens_exact655 (files : List OriginalFile) (p : UpperProducer655)
    (tokens : ReleaseTokens654) :
    readUpperReleaseTokens655 files p = some tokens ↔ UpperReleaseTokensWritten655 files p tokens := by
  constructor
  · intro rd
    simp only [readUpperReleaseTokens655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨a,ha,b,hb,e⟩ := rd
    cases Option.some.inj e
    exact ⟨(upper_child_tokens_exact655 _ _ _ _).mp ha,(upper_child_tokens_exact655 _ _ _ _).mp hb⟩
  · rintro ⟨a,b⟩
    have ha := (upper_child_tokens_exact655 _ _ _ _).mpr a
    have hb := (upper_child_tokens_exact655 _ _ _ _).mpr b
    cases tokens
    simp [readUpperReleaseTokens655,ha,hb]

/-- Successful original producer attestation always supplies all four
physical token windows, including late role defaults and explicit impl
overrides. The proof starts from independent old release evidence. -/
theorem upper_release_tokens_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) :
    ∃ tokens, readUpperReleaseTokens655 files p = some tokens ∧ UpperReleaseTokensWritten655 files p tokens := by
  have preCopy := pre
  obtain ⟨e,t,r,_,prod⟩ := pre
  obtain ⟨_,_,_,_,_,x,producer,release⟩ := prod
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,left,right,_,_,_⟩ := producer
  obtain ⟨_,_,_,_,_,releaseLeft,releaseRight,_,_,_,_,_,_,_⟩ := release
  obtain ⟨a,ha⟩ := upper_child_tokens_total655 preCopy left releaseLeft
  obtain ⟨b,hb⟩ := upper_child_tokens_total655 preCopy right releaseRight
  exact ⟨⟨a,b⟩,(upper_release_tokens_exact655 _ _ _).mpr ⟨ha,hb⟩,⟨ha,hb⟩⟩

/-- Every readback of a checked retained producer has these exact
file-qualified windows; there is neither a second answer nor a reason
to rerun or filter the earlier row election. -/
theorem upper_release_tokens_unique655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : UpperProducer655} (pre : UpperOrigin655 files q p) :
    ∃ tokens, UpperReleaseTokensWritten655 files p tokens ∧
      ∀ other, UpperReleaseTokensWritten655 files p other → other = tokens := by
  obtain ⟨tokens,rd,origin⟩ := upper_release_tokens_total655 pre
  refine ⟨tokens,origin,fun other actual => ?_⟩
  exact Option.some.inj (((upper_release_tokens_exact655 _ _ _).mpr actual).symm.trans rd)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
