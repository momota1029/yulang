import Yulang.GeneralDeclarativeI65I74SurfaceS1CatalogOrder574

/-! I-111 S1, round 2. The complementary parts of the frozen exact-tape
relation: written links, source gaps and byte coverage, independently
decoded source structure, and the general executable construction. -/


/-! ## Original lexical links -/

set_option maxHeartbeats 5000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

private def getImpl (f : File) (i : Nat) : Option Impl :=
  (atStmt f i).bind fun | .implementation d => some d | _ => none
private def getRole (f : File) (i : Nat) : Option (String × String) :=
  (atStmt f i).bind fun | .role n _ _ m _ => some (n,m) | _ => none
private def getEnum (f : File) (i : Nat) : Option String :=
  (atStmt f i).bind fun | .enum n _ => some n | _ => none
private def getRec (f : File) (i : Nat) : Option RecBinder :=
  (atStmt f i).bind fun | .recursive r => some r | _ => none
private def getCall (f : File) (i : Nat) : Option Call :=
  (atStmt f i).bind fun | .invocation c => some c | _ => none
private def getName : Head → Option String
  | .named n => some n
  | .list _ => none

@[simp] private theorem getImpl_spec (f : File) (i : Nat) (d : Impl) :
    getImpl f i = some d ↔ ImplAt f i d := by
  cases h : atStmt f i with
  | none => simp [getImpl,ImplAt,h]
  | some src => cases src <;> simp [getImpl,ImplAt,h]

@[simp] private theorem getRole_spec (f : File) (i : Nat) (n m : String) :
    getRole f i = some (n,m) ↔ RoleAt f i n m := by
  cases h : atStmt f i with
  | none => simp [getRole,RoleAt,h]
  | some src => cases src <;> simp [getRole,RoleAt,h]

@[simp] private theorem getEnum_spec (f : File) (i : Nat) (n : String) :
    getEnum f i = some n ↔ DeclTypeAt f i n := by
  cases h : atStmt f i with
  | none => simp [getEnum,DeclTypeAt,EnumAt,h]
  | some src => cases src <;> simp [getEnum,DeclTypeAt,EnumAt,h]

@[simp] private theorem getRec_spec (f : File) (i : Nat) (r : RecBinder) :
    getRec f i = some r ↔ RecAt f i r := by
  cases h : atStmt f i with
  | none => simp [getRec,RecAt,h]
  | some src => cases src <;> simp [getRec,RecAt,h]

@[simp] private theorem getCall_spec (f : File) (i : Nat) (c : Call) :
    getCall f i = some c ↔ CallAt f i c := by
  cases h : atStmt f i with
  | none => simp [getCall,CallAt,h]
  | some src => cases src <;> simp [getCall,CallAt,h]

@[simp] private theorem getName_spec (h : Head) (n : String) :
    getName h = some n ↔ h = .named n := by
  cases h <;> simp [getName]

private def checks (o : Option α) (test : α → Bool) : Bool :=
  match o with
  | none => false
  | some a => test a

private theorem checks_spec {o : Option α} {test : α → Bool} :
    checks o test = true ↔ ∃ a, o = some a ∧ test a = true := by
  cases o <;> simp [checks]

/-- A question about an existing pair of original positions. This is
deliberately independent of selection, typing or the generated catalog. -/
def originalLinkB (f : File) (a : Link) : Bool :=
  match a.site with
  | .implRole => checks (getImpl f a.owner) fun d =>
      decide (getRole f a.target = some (d.roleName,d.method))
  | .rigidHead => checks (getImpl f a.owner) fun d =>
      checks (getName d.head) fun n => decide (getEnum f a.target = some n)
  | .whereRole => checks (getImpl f a.owner) fun d =>
      checks d.prereq fun c => checks (getRole f a.target) fun nm => decide (nm.1 = c.value.roleName)
  | .whereBinder => checks (getImpl f a.owner) fun d =>
      checks d.prereq fun c => decide (d.head = .list c.value.binder ∧ a.target = a.owner)
  | .selfCallee => checks (getRec f a.owner) fun r =>
      decide (r.callee = r.name ∧ a.target = a.owner)
  | .selfArgument => checks (getRec f a.owner) fun r =>
      decide (r.argument = r.param ∧ a.target = a.owner)
  | .methodRole => checks (getCall f a.owner) fun c =>
      checks (getRole f a.target) fun nm => decide (nm.2 = c.method)
  | .receiverSource => checks (getCall f a.owner) fun c =>
      decide ((.inl a.target) ∈ sourceItems f c.item.value ∨
        ((.inr a.target) ∈ sourceItems f c.item.value ∧ a.target < a.owner))

theorem original_link_decision_exact (f : File) (a : Link) :
    originalLinkB f a = true ↔ OriginalLink f a := by
  obtain ⟨i,site,j⟩ := a
  cases site <;> simp only [originalLinkB,OriginalLink,checks_spec,decide_eq_true_eq,
    getImpl_spec,getRole_spec,getEnum_spec,getName_spec,getRec_spec,getCall_spec]
  case rigidHead =>
    constructor
    · rintro ⟨d,h,n,k,z⟩
      exact ⟨d,n,h,k,z⟩
    · rintro ⟨d,n,h,k,z⟩
      exact ⟨d,h,n,k,z⟩
  case whereRole =>
    constructor
    · rintro ⟨d,h,c,m,⟨n,method⟩,same,z⟩
      change n = c.value.roleName at z
      subst n
      exact ⟨d,c,h,m,method,(getRole_spec _ _ _ _).1 same⟩
    · rintro ⟨d,c,h,m,method,z⟩
      exact ⟨d,h,c,m,(c.value.roleName,method),(getRole_spec _ _ _ _).2 z,rfl⟩
  case whereBinder =>
    constructor
    · rintro ⟨d,h,c,k,q,z⟩
      exact ⟨d,c,h,k,q,z⟩
    · rintro ⟨d,c,h,k,q,z⟩
      exact ⟨d,h,c,k,q,z⟩
  case methodRole =>
    constructor
    · rintro ⟨c,h,⟨n,m⟩,z,em⟩
      change m = c.method at em
      subst m
      exact ⟨c,n,h,(getRole_spec _ _ _ _).1 z⟩
    · rintro ⟨c,n,h,z⟩
      exact ⟨c,h,(n,c.method),(getRole_spec _ _ _ _).2 z,rfl⟩
  case receiverSource => rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574


set_option maxHeartbeats 6000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

theorem at_stmt_has_original_index {f : File} {i : Nat} {s : Statement}
    (h : atStmt f i = some s) : i < f.statements.length := by
  by_cases ih : i < f.statements.length
  · exact ih
  · have k : f.statements[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt ih)
    unfold atStmt at h
    rw [k] at h
    contradiction

private theorem role_bound {f : File} {i : Nat} {n m : String}
    (h : RoleAt f i n m) : i < f.statements.length := by
  obtain ⟨b,r,span,e⟩ := h
  exact at_stmt_has_original_index e

private theorem enum_bound {f : File} {i : Nat} {n : String}
    (h : DeclTypeAt f i n) : i < f.statements.length := by
  obtain ⟨_,e⟩ := h
  exact at_stmt_has_original_index e

private theorem source_item_bound {f : File} {o : Operand} {a : Nat ⊕ Nat}
    (h : SourceItem f o a) : a.elim id id < f.statements.length := by
  unfold SourceItem sourceItems at h
  obtain ⟨⟨s,i⟩,mem,tag⟩ := List.mem_filterMap.1 h
  have ib : i < f.statements.length :=
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.1 mem)).choose
  cases sv : s.value <;> cases o <;> simp only [sv] at tag <;> try contradiction
  all_goals
    split at tag
    · cases tag; exact ib
    · contradiction

theorem original_link_indices {f : File} {a : Link} (h : OriginalLink f a) :
    a.owner < f.statements.length ∧ a.target < f.statements.length := by
  cases k : a.site <;> simp only [OriginalLink,k] at h
  case implRole =>
    obtain ⟨d,e,p⟩ := h
    exact ⟨at_stmt_has_original_index e,role_bound p⟩
  case rigidHead =>
    obtain ⟨d,n,e,_,p⟩ := h
    exact ⟨at_stmt_has_original_index e,enum_bound p⟩
  case whereRole =>
    obtain ⟨d,c,e,_,m,p⟩ := h
    exact ⟨at_stmt_has_original_index e,role_bound p⟩
  case whereBinder =>
    obtain ⟨d,c,e,_,_,eq⟩ := h
    exact ⟨at_stmt_has_original_index e,eq ▸ at_stmt_has_original_index e⟩
  case selfCallee =>
    obtain ⟨r,e,_,eq⟩ := h
    exact ⟨at_stmt_has_original_index e,eq ▸ at_stmt_has_original_index e⟩
  case selfArgument =>
    obtain ⟨r,e,_,eq⟩ := h
    exact ⟨at_stmt_has_original_index e,eq ▸ at_stmt_has_original_index e⟩
  case methodRole =>
    obtain ⟨c,n,e,p⟩ := h
    exact ⟨at_stmt_has_original_index e,role_bound p⟩
  case receiverSource =>
    obtain ⟨c,e,m⟩ := h
    refine ⟨at_stmt_has_original_index e,?_⟩
    rcases m with p | ⟨p,k⟩
    · exact source_item_bound p
    · exact source_item_bound p

def linkSites : List LinkSite :=
  [.implRole,.rigidHead,.whereRole,.whereBinder,.selfCallee,.selfArgument,.methodRole,.receiverSource]

private theorem site_is_listed (s : LinkSite) : s ∈ linkSites := by
  cases s <;> decide

private theorem linkSite_rank_lt (s : LinkSite) : s.rank < 8 := by
  cases s <;> decide

private instance siteRankDec : DecidableRel (fun a b : LinkSite => a.rank < b.rank) :=
  fun a b => inferInstanceAs (Decidable (a.rank < b.rank))

private theorem link_sites_order : linkSites.Pairwise (fun a b => a.rank < b.rank) := by
  decide

def linksAtSite (n owner : Nat) (s : LinkSite) : List Link :=
  (List.range n).map (fun i => ⟨owner,s,i⟩)

def linksAtOwner (n owner : Nat) : List Link :=
  linkSites.flatMap (linksAtSite n owner)

def allLinkAddresses (n : Nat) : List Link :=
  (List.range n).flatMap (linksAtOwner n)

private theorem mem_links_at_site {n owner : Nat} {s : LinkSite} {a : Link}
    (h : a ∈ linksAtSite n owner s) :
    a.owner = owner ∧ a.site = s ∧ a.target < n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,rfl,List.mem_range.mp hi⟩

private theorem mem_links_at_owner {n owner : Nat} {a : Link} (h : a ∈ linksAtOwner n owner) :
    a.owner = owner ∧ a.target < n := by
  obtain ⟨s,_,ho⟩ := List.mem_flatMap.mp h
  have k := mem_links_at_site ho
  exact ⟨k.1,k.2.2⟩

theorem all_link_addresses_coverage (n : Nat) (a : Link) :
    a ∈ allLinkAddresses n ↔ a.owner < n ∧ a.target < n := by
  constructor
  · intro h
    obtain ⟨i,mi,owner⟩ := List.mem_flatMap.mp h
    obtain ⟨o,t⟩ := mem_links_at_owner owner
    exact ⟨o ▸ List.mem_range.mp mi,t⟩
  · obtain ⟨i,s,j⟩ := a
    rintro ⟨hi,hj⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
      ⟨s,site_is_listed s,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩⟩

private theorem links_at_site_order (n i : Nat) (s : LinkSite) :
    (linksAtSite n i s).Pairwise Link.before := by
  unfold linksAtSite
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_range (n:=n)).imp
  intro a b lt
  exact Or.inr ⟨rfl,lt⟩

private theorem links_at_owner_order (n i : Nat) : (linksAtOwner n i).Pairwise Link.before := by
  unfold linksAtOwner
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro s _
    exact links_at_site_order n i s
  · apply link_sites_order.imp
    intro a b h x hx y hy
    have hxa := mem_links_at_site hx
    have hyb := mem_links_at_site hy
    left
    unfold Link.address
    rw [hxa.1,hxa.2.1,hyb.1,hyb.2.1]
    omega

theorem all_link_addresses_order (n : Nat) : (allLinkAddresses n).Pairwise Link.before := by
  unfold allLinkAddresses
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    exact links_at_owner_order n i
  · apply (List.pairwise_lt_range (n:=n)).imp
    intro i j h x hx y hy
    have xi := (mem_links_at_owner hx).1
    have yj := (mem_links_at_owner hy).1
    have xlim := linkSite_rank_lt x.site
    left
    unfold Link.address
    rw [xi,yj]
    omega

/-- A finite lexicographic product, then stable filtering by the decidable
written-source relation. Candidate identities are not fused or selected. -/
def linkCatalog (f : File) : List Link :=
  (allLinkAddresses f.statements.length).filter (originalLinkB f)

theorem link_catalog_order (f : File) : (linkCatalog f).Pairwise Link.before :=
  (all_link_addresses_order _).filter _

theorem link_catalog_exact (f : File) (a : Link) :
    a ∈ linkCatalog f ↔ OriginalLink f a := by
  rw [linkCatalog,List.mem_filter,all_link_addresses_coverage,original_link_decision_exact]
  exact ⟨And.right,fun h => ⟨original_link_indices h,h⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

/-! ## Source gaps and reconstruction of bytes -/

set_option maxHeartbeats 5000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

/-- A leading gap, then one gap between contiguous source rows, then
the final gap. Zero-length gaps are retained, including at the endpoints. -/
def gapsFrom (f : File) (previous : Nat) : List (Located Statement) → List Bytes
  | [] => [sourceSlice f ⟨previous,f.text.utf8ByteSize⟩]
  | s :: ss => sourceSlice f ⟨previous,s.span.startByte⟩ :: gapsFrom f s.span.endByte ss

def gapCatalog (f : File) : List Bytes :=
  gapsFrom f 0 f.statements

theorem gaps_from_length (f : File) (i : Nat) (xs : List (Located Statement)) :
    (gapsFrom f i xs).length = xs.length+1 := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih => simp [gapsFrom,ih,Nat.add_assoc]

theorem gap_catalog_length (f : File) :
    (gapCatalog f).length = f.statements.length+1 := gaps_from_length _ _ _

def gapFromSpan (f : File) (prev : Nat) (xs : List (Located Statement)) (i : Nat) : Span :=
  let start := if i = 0 then prev else (xs[i-1]?.map (·.span.endByte)).getD f.text.utf8ByteSize
  let finish := (xs[i]?.map (·.span.startByte)).getD f.text.utf8ByteSize
  ⟨start,finish⟩

theorem gap_from_io {f : File} {prev : Nat} {xs : List (Located Statement)} {i : Nat}
    (h : i ≤ xs.length) :
    (gapsFrom f prev xs)[i]? = some (sourceSlice f (gapFromSpan f prev xs i)) := by
  induction xs generalizing prev i with
  | nil =>
    have e : i = 0 := by simpa using h
    subst i
    rfl
  | cons s xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : i ≤ xs.length := Nat.le_of_succ_le_succ h
      rw [gapsFrom,List.getElem?_cons_succ,ih hi]
      cases i with
      | zero => rfl
      | succ i => rfl

theorem gap_from_span_matches_tape {f : File} {t : Tape}
    (top : t.top = topCatalog f) (len : t.byteLength = f.text.utf8ByteSize) (i : Nat) :
    t.gapSpan i = gapFromSpan f 0 f.statements i := by
  unfold Tape.gapSpan gapFromSpan
  rw [top,len]
  simp only [topCatalog,List.getElem?_map,Option.map_map,Function.comp_def,rawTop]

private theorem two_slices_join {f : File} {i j k : Nat} (ij : i ≤ j) (jk : j ≤ k) :
    sourceSlice f ⟨i,j⟩ ++ sourceSlice f ⟨j,k⟩ = sourceSlice f ⟨i,k⟩ := by
  have h : f.text.toUTF8.extract i j ++ f.text.toUTF8.extract j k = f.text.toUTF8.extract i k := by
    rw [ByteArray.extract_append_extract,Nat.min_eq_left ij,Nat.max_eq_right jk]
  have output := congrArg (fun v : ByteArray => v.data.toList) h
  simpa only [sourceSlice,ByteArray.data_append,Array.toList_append] using output

def orderedCuts (endByte : Nat) (previous : Nat) : List (Located Statement) → Prop
  | [] => previous ≤ endByte
  | s :: ss => previous ≤ s.span.startByte ∧ s.span.startByte ≤ s.span.endByte ∧
      orderedCuts endByte s.span.endByte ss

private theorem ordered_cuts_end {n start : Nat} {xs : List (Located Statement)}
    (h : orderedCuts n start xs) : start ≤ n := by
  induction xs generalizing start with
  | nil => exact h
  | cons a as ih => exact Nat.le_trans h.1 (Nat.le_trans h.2.1 (ih h.2.2))

/-- An explicit specification of concatenating the generated gaps and
the statement slices. No lexer or interpreter is used to fill bytes. -/
def bytesFrom (f : File) (previous : Nat) : List (Located Statement) → Bytes
  | [] => sourceSlice f ⟨previous,f.text.utf8ByteSize⟩
  | s :: ss => (sourceSlice f ⟨previous,s.span.startByte⟩ ++ sourceSlice f s.span) ++
      bytesFrom f s.span.endByte ss

theorem bytes_from_main_cut {f : File} {previous : Nat} {xs : List (Located Statement)}
    (h : orderedCuts f.text.utf8ByteSize previous xs) :
    bytesFrom f previous xs = sourceSlice f ⟨previous,f.text.utf8ByteSize⟩ := by
  induction xs generalizing previous with
  | nil => rfl
  | cons s xs ih =>
    unfold bytesFrom
    rw [ih h.2.2]
    change (sourceSlice f ⟨previous,s.span.startByte⟩ ++
      sourceSlice f ⟨s.span.startByte,s.span.endByte⟩) ++
      sourceSlice f ⟨s.span.endByte,f.text.utf8ByteSize⟩ =
      sourceSlice f ⟨previous,f.text.utf8ByteSize⟩
    rw [two_slices_join h.1 h.2.1,two_slices_join
      (Nat.le_trans h.1 h.2.1) (ordered_cuts_end h.2.2)]

private theorem zip_slices_uses_bytes_from (f : File) (prev : Nat) (xs : List (Located Statement)) :
    ((gapsFrom f prev xs).zip (xs.map (rawTop f))).flatMap (fun (gap,row) => gap ++ row.raw.bytes) ++
      (gapsFrom f prev xs)[xs.length]?.getD [] = bytesFrom f prev xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons s xs ih =>
    simp only [gapsFrom,List.map_cons,List.zip_cons_cons,List.flatMap_cons,List.length_cons,
      List.getElem?_cons_succ,rawTop,bytesFrom]
    rw [List.append_assoc,ih]

theorem whole_bytes_from_faithful_gaps {f : File} {t : Tape}
    (top : t.top = topCatalog f) (gaps : t.gaps = gapCatalog f)
    (bounds : orderedCuts f.text.utf8ByteSize 0 f.statements) :
    t.rebuildBytes = f.text.toUTF8.data.toList := by
  unfold Tape.rebuildBytes
  rw [gaps,top]
  unfold gapCatalog topCatalog
  rw [List.length_map,zip_slices_uses_bytes_from,bytes_from_main_cut bounds]
  unfold sourceSlice
  exact congrArg (fun b : ByteArray => b.data.toList)
    (show f.text.toUTF8.extract 0 f.text.utf8ByteSize = f.text.toUTF8 from ByteArray.extract_zero_size)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574


set_option maxHeartbeats 5000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

private def edgePass (f : File) (a : Located Statement × Located Statement) : Bool :=
  decide (a.1.span.endByte < a.2.span.startByte) &&
    OnlyNewlines f a.1.span.endByte a.2.span.startByte

private def leads (f : File) (previous : Nat) (xs : List (Located Statement)) : Bool :=
  match xs.head? with
  | some s => OnlyNewlines f previous s.span.startByte
  | none => OnlyNewlines f previous f.text.utf8ByteSize

private def adjacent (f : File) (xs : List (Located Statement)) : Bool :=
  (xs.zip (xs.drop 1)).all (edgePass f)

private def trails (f : File) (xs : List (Located Statement)) : Bool :=
  match xs.getLast? with
  | some s => OnlyNewlines f s.span.endByte f.text.utf8ByteSize
  | none => true

private theorem text_parts {f : File} (scope : TextScope f = true) :
    leads f 0 f.statements = true ∧ adjacent f f.statements = true ∧ trails f f.statements = true := by
  have h : (f.statements.all (SourceSpelling f) && leads f 0 f.statements &&
      adjacent f f.statements && trails f f.statements) = true := scope
  simp only [Bool.and_eq_true_iff] at h
  exact ⟨h.1.1.2,h.1.2,h.2⟩

private theorem adjacent_cons {f : File} {s t : Located Statement} {xs : List (Located Statement)}
    (h : adjacent f (s::t::xs) = true) :
    edgePass f (s,t) = true ∧ adjacent f (t::xs) = true := by
  exact Bool.and_eq_true_iff.mp h

private theorem adjacent_tail {f : File} {s : Located Statement} {xs : List (Located Statement)}
    (h : adjacent f (s::xs) = true) : adjacent f xs = true := by
  cases xs with
  | nil => rfl
  | cons t xs => exact (adjacent_cons h).2

private theorem trails_tail {f : File} {s : Located Statement} {xs : List (Located Statement)}
    (h : trails f (s::xs) = true) : trails f xs = true := by
  cases xs with
  | nil => rfl
  | cons a as =>
    simpa only [trails,List.getLast?_cons_cons] using h

private theorem new_leading_gap {f : File} {s : Located Statement} {xs : List (Located Statement)}
    (h : adjacent f (s::xs) = true) (last : trails f (s::xs) = true) :
    leads f s.span.endByte xs = true := by
  cases xs with
  | nil => exact last
  | cons a as =>
    have e := (adjacent_cons h).1
    exact (Bool.and_eq_true_iff.mp e).2

private theorem is_lf_list {f : File} {a b : Nat} (h : OnlyNewlines f a b = true) :
    (sourceSlice f ⟨a,b⟩).all (· == 10) = true := by
  simpa only [sourceSlice,OnlyNewlines,Array.all_toList] using h

private theorem every_computed_gap_is_LF {f : File} {previous : Nat} {xs : List (Located Statement)}
    (first : leads f previous xs = true) (adj : adjacent f xs = true) (last : trails f xs = true)
    (g : Bytes) (m : g ∈ gapsFrom f previous xs) :
    g.all (· == 10) = true := by
  induction xs generalizing previous with
  | nil =>
    change g ∈ [sourceSlice f ⟨previous,f.text.utf8ByteSize⟩] at m
    obtain rfl := List.mem_singleton.mp m
    exact is_lf_list first
  | cons a as ih =>
    change g ∈ sourceSlice f ⟨previous,a.span.startByte⟩ :: gapsFrom f a.span.endByte as at m
    rcases List.mem_cons.mp m with eq | tail
    · subst g
      exact is_lf_list first
    · exact ih (new_leading_gap adj last) (adjacent_tail adj) (trails_tail last) tail

theorem gap_catalog_reads_exact_bytes {f : File} {t : Tape}
    (scope : TextScope f = true)
    (top : t.top = topCatalog f) (len : t.byteLength = f.text.utf8ByteSize)
    (gaps : t.gaps = gapCatalog f) (i : Nat) (bound : i ≤ f.statements.length) :
    t.gaps[i]? = some (sourceSlice f (t.gapSpan i)) ∧
      (sourceSlice f (t.gapSpan i)).all (· == 10) = true := by
  have h : (gapsFrom f 0 f.statements)[i]? = some (sourceSlice f (t.gapSpan i)) := by
    rw [gap_from_span_matches_tape top len]
    exact gap_from_io bound
  have ⟨headGap,adj,last⟩ := text_parts scope
  refine ⟨?_,every_computed_gap_is_LF headGap adj last _ (List.mem_of_getElem? h)⟩
  rw [gaps,gapCatalog]
  exact h

private theorem ordered_of_extent {f : File} {xs : List (Located Statement)} {previous : Nat}
    (prevBound : previous ≤ f.text.utf8ByteSize)
    (lead : ∀ a, xs.head? = some a → previous ≤ a.span.startByte)
    (spans : ∀ a ∈ xs, a.span.startByte ≤ a.span.endByte ∧ a.span.endByte ≤ f.text.utf8ByteSize)
    (adj : adjacent f xs = true) :
    orderedCuts f.text.utf8ByteSize previous xs := by
  induction xs generalizing previous with
  | nil => exact prevBound
  | cons a as ih =>
    have ha := spans a List.mem_cons_self
    refine ⟨lead a rfl,ha.1,ih ha.2 ?_ (fun z hz => spans z (List.mem_cons_of_mem _ hz)) (adjacent_tail adj)⟩
    intro z zHead
    cases as with
    | nil => contradiction
    | cons b bs =>
      have ab : a.span.endByte < b.span.startByte :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (adjacent_cons adj).1).1
      have same : b = z := Option.some.inj zHead
      subst z
      exact Nat.le_of_lt ab

theorem ordered_cuts_of_syntax {f : File} (span : SpanScope f = true) (text : TextScope f = true) :
    orderedCuts f.text.utf8ByteSize 0 f.statements := by
  refine ordered_of_extent (Nat.zero_le _) (fun _ _ => Nat.zero_le _) ?_ (text_parts text).2.1
  intro a ma
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp span a ma)).1
  have form : 0 ≤ a.span.startByte ∧ a.span.startByte < a.span.endByte ∧
      a.span.endByte ≤ f.text.utf8ByteSize := of_decide_eq_true h
  exact ⟨Nat.le_of_lt form.2.1,form.2.2⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

/-! ## Independent exact syntax readback -/

/-! Reusable library form of the exact-source C573 decoder preflight. -/

set_option maxHeartbeats 6000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Decoder574

/-- The grammar determines a unique payload and span for an owner and site.
The proof does not assume a decoder, that the tape is canonical, or that the
file belongs to SyntaxScope. Original ownership itself is already rigid. -/
theorem original_piece_unique {f i p q a b}
    (hp : OriginalPieceAt f i p a)
    (hq : OriginalPieceAt f i q b)
    (site : p.site = q.site) : p = q ∧ a = b := by
  obtain ⟨⟨outer,s⟩,hr,_,r⟩ := hp
  obtain ⟨row,hs,_,t⟩ := hq
  have same := Option.some.inj (hr.symm.trans hs)
  subst row
  cases s <;> cases p <;> cases q <;> simp_all [Piece.site]

theorem attached_child_eq {f : File} {x y : Child}
    (hx : OriginalPieceAt f x.owner x.piece x.raw.span ∧
      x.raw.bytes = sourceSlice f x.raw.span)
    (hy : OriginalPieceAt f y.owner y.piece y.raw.span ∧
      y.raw.bytes = sourceSlice f y.raw.span)
    (ow : x.owner = y.owner) (si : x.piece.site = y.piece.site) :
    x = y := by
  obtain ⟨ow1,⟨sp1,b1⟩,p1⟩ := x
  obtain ⟨ow2,⟨sp2,b2⟩,p2⟩ := y
  change ow1 = ow2 at ow
  subst ow2
  obtain ⟨p,sp⟩ := original_piece_unique hx.1 hy.1 si
  cases p; cases sp
  have eq := hx.2.trans hy.2.symm
  cases eq
  rfl

theorem find_child_present {f : File} {t : Tape} {x : Child}
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span)
    (hx : OriginalPieceAt f x.owner x.piece x.raw.span ∧
      x.raw.bytes = sourceSlice f x.raw.span) :
    t.child x.owner x.piece.site = some x := by
  have m := (coverage x).2 hx
  have known : ∃ e ∈ t.children, (decide (e.owner = x.owner ∧ e.piece.site = x.piece.site)) = true :=
    ⟨x,m,decide_eq_true (by simp)⟩
  unfold Tape.child
  cases hit : t.children.find? (fun e => decide (e.owner = x.owner ∧ e.piece.site = x.piece.site)) with
  | none =>
    have no := List.find?_eq_none.mp hit
    obtain ⟨s,hs,h⟩ := known
    specialize no s hs
    simp [h] at no
  | some e =>
    have eMem := List.mem_of_find?_eq_some hit
    have isMatch : decide (e.owner = x.owner ∧ e.piece.site = x.piece.site) = true := (List.find?_eq_some_iff_append.mp hit).1
    have eMatch := of_decide_eq_true isMatch
    rw [attached_child_eq ((coverage e).1 eMem) hx eMatch.1 eMatch.2]

theorem find_child_absent {f : File} {t : Tape} {i : Nat} {s : Site}
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span)
    (noneWritten : ∀ part sp, part.site = s → ¬ OriginalPieceAt f i part sp) :
    t.child i s = none := by
  unfold Tape.child
  apply List.find?_eq_none.mpr
  intro e mem
  suffices ¬ (e.owner = i ∧ e.piece.site = s) by simp [this]
  rintro ⟨k, h⟩
  have orig := ((coverage e).1 mem).1
  rw [k] at orig
  exact noneWritten _ _ h orig

private theorem source_child {f : File} {t : Tape} {i : Nat} {s : Span} {part : Piece}
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span)
    (hp : OriginalPieceAt f i part s) :
    t.child i part.site = some ⟨i,⟨s,sourceSlice f s⟩,part⟩ :=
  find_child_present (x := ⟨i,⟨s,sourceSlice f s⟩,part⟩) coverage ⟨hp,rfl⟩

private theorem inside_trans {a b c : Span}
    (ab : Span.inside a b = true) (bc : Span.inside b c = true) : Span.inside a c = true := by
  unfold Span.inside at *
  simp only [decide_eq_true_eq] at ab bc ⊢
  omega

/-- Proposed decoder proof for the next round. Its hypotheses are directly
checkable from source top entries and child membership, not the round-trip. -/
theorem read_statement_from_top_and_child_catalog {f : File} {t : Tape}
    {i : Nat} {src : Located Statement} (atSrc : f.statements[i]? = some src)
    (spans : SpanScope f = true)
    (top : t.top[i]? = some ⟨⟨src.span,sourceSlice f src.span⟩, headerOf src.value⟩)
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span) :
    t.atStatement i = some src := by
  have all := List.all_eq_true.mp spans src (List.mem_of_getElem? atSrc)
  have spanInfo := (Bool.and_eq_true_iff.mp all).2
  obtain ⟨outer, s⟩ := src
  cases s with
  | enum n a => simp [Tape.atStatement,top,headerOf]
  | role n b r m sp =>
    have h : OriginalPieceAt f i .roleSignature sp := ⟨_,atSrc,spanInfo,rfl⟩
    have readAt : t.child i .roleMember = some ⟨i,⟨sp,sourceSlice f sp⟩,.roleSignature⟩ :=
      source_child coverage h
    simp [Tape.atStatement,top,headerOf,readAt]
  | recursive s =>
    have h : OriginalPieceAt f i .recursiveExpr s.rhs := ⟨_,atSrc,spanInfo,rfl⟩
    have readAt : t.child i .recursiveRhs = some ⟨i,⟨s.rhs,sourceSlice f s.rhs⟩,.recursiveExpr⟩ :=
      source_child coverage h
    simp [Tape.atStatement,top,headerOf,readAt]
  | invocation c =>
    have hs : Span.inside outer c.site = true ∧ Span.inside c.site c.item.span = true :=
      Bool.and_eq_true_iff.mp spanInfo
    have h : OriginalPieceAt f i .callExpr c.site := ⟨_,atSrc,hs.1,rfl⟩
    have h₂ : OriginalPieceAt f i (.listItem c.item.value) c.item.span :=
      ⟨_,atSrc,inside_trans hs.1 hs.2,rfl⟩
    have readAt : t.child i .callRhs = some ⟨i,⟨c.site,sourceSlice f c.site⟩,.callExpr⟩ :=
      source_child coverage h
    have readItem : t.child i .receiverItem =
        some ⟨i,⟨c.item.span,sourceSlice f c.item.span⟩,.listItem c.item.value⟩ :=
      source_child coverage h₂
    simp [Tape.atStatement,top,headerOf,readAt,readItem]
  | implementation d =>
    have hBody : Span.inside outer d.rhs.span = true := (Bool.and_eq_true_iff.mp spanInfo).1
    have h : OriginalPieceAt f i (.memberQuoted d.rhs.value) d.rhs.span :=
      ⟨_,atSrc,hBody,rfl⟩
    have readAt : t.child i .implMember =
        some ⟨i,⟨d.rhs.span,sourceSlice f d.rhs.span⟩,.memberQuoted d.rhs.value⟩ :=
      source_child coverage h
    cases hc : d.prereq with
    | none =>
      have absent : t.child i .literalWhere = none := by
        apply find_child_absent coverage
        intro part sp key ⟨src', loc, _, ok⟩
        have := Option.some.inj (loc.symm.trans atSrc)
        subst src'
        cases part <;> simp [Piece.site] at key
        case clause value =>
          change d.prereq = some ⟨sp,value⟩ at ok
          rw [hc] at ok
          contradiction
      simp [Tape.atStatement,top,headerOf,readAt,absent]
      rw [← hc]
    | some rq =>
      have spec := (Bool.and_eq_true_iff.mp spanInfo).2
      change (match d.prereq with
        | none => true
        | some req => Span.inside outer req.span && decide (req.span.endByte ≤ d.rhs.span.startByte)) = true at spec
      rw [hc] at spec
      have rqInside := (Bool.and_eq_true_iff.mp spec).1
      have hr : OriginalPieceAt f i (.clause rq.value) rq.span :=
        ⟨_,atSrc,rqInside,by cases rq; exact hc⟩
      have readWhere : t.child i .literalWhere =
          some ⟨i,⟨rq.span,sourceSlice f rq.span⟩,.clause rq.value⟩ :=
        source_child coverage hr
      simp [Tape.atStatement,top,headerOf,readAt,readWhere]
      have e : some (⟨rq.span,rq.value⟩ : Located Clause) = d.prereq := hc.symm
      rw [e]

private theorem mapM_congr_mem {α β : Type} {xs : List α}
    {a b : α → Option β} (h : ∀ x, x ∈ xs → a x = b x) :
    xs.mapM a = xs.mapM b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem read_all_by_index {α : Type} (xs : List α) :
    (List.range xs.length).mapM (fun i => xs[i]?) = some xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons,List.mapM_map]
    change ((List.range as.length).mapM (fun i => as[i]?)).bind (fun ys => some (a :: ys)) = some (a :: as)
    rw [ih]; rfl

theorem read_whole_syntax_from_top_and_child_catalog {f : File} {t : Tape}
    (spans : SpanScope f = true)
    (topCount : t.top.length = f.statements.length)
    (top : ∀ (i : Nat) (src : Located Statement), f.statements[i]? = some src →
      t.top[i]? = some (⟨⟨src.span,sourceSlice f src.span⟩, headerOf src.value⟩ : Top))
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span) :
    t.rebuildStatements = some f.statements := by
  unfold Tape.rebuildStatements
  rw [topCount, ← read_all_by_index f.statements]
  apply mapM_congr_mem
  intro i m
  have ih := List.mem_range.mp m
  have loc : f.statements[i]? = some f.statements[i] := List.getElem?_eq_getElem ih
  rw [loc]
  exact read_statement_from_top_and_child_catalog loc spans (top i _ loc) coverage


end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Decoder574

/-! ## Executable tape and frozen contract -/

set_option maxHeartbeats 6000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

/-- This emitter accepts a located grammar file and the actual call's
statement ordinal. It has no access to an elected candidate, a CST
certificate from another parser, type constraints, or a semantic model. -/
def emittedTape (f : File) (q : Nat) : Tape :=
  ⟨f.text.utf8ByteSize, topCatalog f, childCatalog f, registryCatalog f,
    linkCatalog f, gapCatalog f, q⟩

def emit (f : File) (q : Nat) : Option Tape :=
  some (emittedTape f q)

theorem syntax_scope_has_text_and_spans {f : File} (h : SyntaxScope f) :
    SpanScope f = true ∧ TextScope f = true := by
  unfold SyntaxScope at h
  simp only [Bool.and_eq_true_iff] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2⟩

theorem emitted_tape_reads_original_statement {f : File} {q i : Nat} {s : Located Statement}
    (span : SpanScope f = true) (loc : f.statements[i]? = some s) :
    (emittedTape f q).atStatement i = some s :=
  Decoder574.read_statement_from_top_and_child_catalog loc span
    (top_catalog_lookup loc) (child_catalog_exact span)

theorem emitted_tape_reads_actual_call {f : File} {q : Nat} {c : Call}
    (span : SpanScope f = true) (call : CallAt f q c) :
    ((emittedTape f q).atStatement (emittedTape f q).callOwner).map Located.value =
      some (.invocation c) := by
  change ((emittedTape f q).atStatement q).map Located.value = _
  unfold CallAt atStmt at call
  cases loc : f.statements[q]? with
  | none =>
    rw [loc] at call
    contradiction
  | some s =>
    rw [loc] at call
    rw [emitted_tape_reads_original_statement span loc]
    exact call

theorem executable_tape_has_every_original_field {f : File} {q : Nat} {c : Call}
    (sc : SyntaxScope f) (atCall : CallAt f q c) :
    ExactTape f q c (emittedTape f q) := by
  have ⟨span,txt⟩ := syntax_scope_has_text_and_spans sc
  refine ⟨rfl,top_catalog_length f,top_catalog_exact f,child_catalog_order f,child_catalog_exact span,
    rfl,?_,link_catalog_order f,link_catalog_exact f,gap_catalog_length f,?_,?_,?_,?_
    ⟩
  · exact registry_catalog_lookup rfl (fun i s h => emitted_tape_reads_original_statement span h)
  · exact gap_catalog_reads_exact_bytes txt rfl rfl rfl
  · exact whole_bytes_from_faithful_gaps rfl rfl (ordered_cuts_of_syntax span txt)
  · exact Decoder574.read_whole_syntax_from_top_and_child_catalog span
      (top_catalog_length f) (fun _ _ h => top_catalog_lookup h) (child_catalog_exact span)
  · exact ⟨rfl,emitted_tape_reads_actual_call span atCall⟩

/-- Close the original frozen C573 goal, not a replacement proposition. -/
theorem frozen_surface_S1_goal : SurfaceS1Goal573 :=
  ⟨emit,fun _ _ _ sc atCall =>
    ⟨_,rfl,executable_tape_has_every_original_field sc atCall⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
