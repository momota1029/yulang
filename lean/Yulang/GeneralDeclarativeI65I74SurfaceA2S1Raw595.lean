import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Lineage595

/-! Physical token spans and the raw syntax ranges are not synonyms.
For the canonical named where argument the raw RHS range contains its
one adjacent ASCII separator space. This is a scoped specification of
the pinned CST, not a claim about arbitrary parser trivia. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)

def rawSpanFor (m : Mark) : Span :=
  if m.site = .whereRhs then ⟨m.span.startByte-1,m.span.endByte⟩ else m.span

def rawSpelling (m : Mark) : String :=
  if m.site = .whereRhs then " " ++ m.token else m.token

theorem where_rhs_lead_ends_in_space {s : Stmt} {p : Part}
    (h : p ∈ parts s) (tag : p.site = .whereRhs) :
    ∃ l : String, p.lead = l ++ " " := by
  cases s with
  | role d =>
    cases ho : d.out with
    | none => simp [parts,ho] at h
    | some o =>
      simp only [parts,ho,List.mem_singleton] at h
      subst p
      contradiction
  | impl d =>
    simp only [parts,List.mem_append] at h
    rcases h with h | h
    · cases hw : d.whereClause with
      | none => simp [hw] at h
      | some w =>
        simp only [hw,partsOfWhere,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h <;> subst p
        · contradiction
        · contradiction
        · contradiction
        · refine ⟨implLead d ++ whereCallee w ++ "(" ++ w.outName ++ " =",?_⟩
          have ascii : " = " = " =" ++ " " := rfl
          simp only [argLead,ascii,String.append_assoc]
    · cases ho : d.output with
      | none => simp [ho] at h
      | some o =>
        simp only [ho,partsOfOutput,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h <;> subst p <;> contradiction
  | enum _ _ => simp [parts] at h
  | recursive _ => simp [parts] at h
  | call _ => simp [parts] at h

theorem source_origin_raw_bytes {f : File} {m : Mark}
    (sc : SyntaxScope f) (h : SourceOrigin f m) :
    readBytes f.text (rawSpanFor m) = (rawSpelling m).toByteArray := by
  by_cases tag : m.site = .whereRhs
  · obtain ⟨row,p,loc,pm,eq⟩ := h
    have pt : p.site = .whereRhs := (congrArg Mark.site eq).symm.trans tag
    obtain ⟨pr,ph⟩ := where_rhs_lead_ends_in_space pm pt
    obtain ⟨l,r,whole,st,_⟩ := scope_factors_original_row sc loc
    have rowText := part_splits_row row.value p pm
    have global : f.text = ((l ++ pr) ++ (" " ++ p.token)) ++ (p.rest ++ r) := by
      simpa only [rowText,ph,String.append_assoc] using whole
    have one : " ".utf8ByteSize = 1 := rfl
    have start : (l ++ pr).utf8ByteSize = m.span.startByte-1 := by
      have raw := congrArg (fun z => z.span.startByte) eq
      change m.span.startByte = row.span.startByte + p.lead.utf8ByteSize at raw
      simp only [String.utf8ByteSize_append,ph,one,← st] at raw ⊢
      omega
    have stop : (l ++ pr).utf8ByteSize + (" " ++ p.token).utf8ByteSize = m.span.endByte := by
      have raw := congrArg (fun z => z.span.endByte) eq
      change m.span.endByte = row.span.startByte+p.lead.utf8ByteSize+p.token.utf8ByteSize at raw
      simp only [String.utf8ByteSize_append,ph,one,← st] at raw ⊢
      omega
    have token : m.token = p.token := congrArg Mark.token eq
    simp only [rawSpanFor,rawSpelling,tag,ite_true,readBytes,token]
    rw [← start,← stop,global]
    exact extract_token (l ++ pr) (" " ++ p.token) (p.rest ++ r)
  · simp only [rawSpanFor,rawSpelling,tag,ite_false]
    exact source_origin_reads_original_bytes sc h

theorem source_mark_inside_original_owner {f : File} {m : Mark}
    (sc : SyntaxScope f) (h : SourceOrigin f m) :
    m.ownerSpan.startByte ≤ m.span.startByte ∧ m.span.startByte ≤ m.span.endByte ∧
    m.span.endByte ≤ m.ownerSpan.endByte ∧ m.ownerSpan.endByte ≤ f.text.utf8ByteSize := by
  obtain ⟨row,p,hit,memb,eq⟩ := h
  have factor := part_splits_row row.value p memb
  obtain ⟨l,r,text,lg,stop⟩ := scope_factors_original_row sc hit
  have sub : row.span.startByte+p.lead.utf8ByteSize+p.token.utf8ByteSize ≤ row.span.endByte := by
    rw [stop,factor]
    simp only [String.utf8ByteSize_append]
    omega
  have fileStop : row.span.endByte ≤ f.text.utf8ByteSize := by
    rw [stop,text,← lg]
    simp only [String.utf8ByteSize_append]
    omega
  -- Keep the owner index fixed while replacing the record fields.
  have witness (i : Nat) :
      (markOf i row p).ownerSpan.startByte ≤ (markOf i row p).span.startByte ∧
      (markOf i row p).span.startByte ≤ (markOf i row p).span.endByte ∧
      (markOf i row p).span.endByte ≤ (markOf i row p).ownerSpan.endByte ∧
      (markOf i row p).ownerSpan.endByte ≤ f.text.utf8ByteSize := by
    dsimp only [markOf,spanAt]
    exact ⟨by omega,by omega,sub,fileStop⟩
  exact eq.symm ▸ witness m.owner

theorem read_positions_base_le_row {start : Nat} {rows : List (Located Stmt)}
    {r : Located Stmt} (ok : readPositions start rows = true) (hit : r ∈ rows) :
    start ≤ r.span.startByte := by
  induction rows generalizing start with
  | nil => simp at hit
  | cons x xs ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at ok
    rcases List.mem_cons.mp hit with h | h
    · subst x
      exact Nat.le_of_eq ok.1.1.symm
    · have later := ih ok.2 h
      omega

/-- Ordered original statement sites are separated even when their
payload strings, kinds or where clauses are exactly identical. -/
theorem read_positions_separate_rows {start : Nat} {rows : List (Located Stmt)}
    {a b : Located Stmt} {i j : Nat}
    (ok : readPositions start rows = true) (x : rows[i]? = some a)
    (y : rows[j]? = some b) (ij : i < j) :
    a.span.endByte+2 ≤ b.span.startByte := by
  induction rows generalizing start i j with
  | nil => simp at x
  | cons row tail ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at ok
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at y
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at x
        subst row
        have later := read_positions_base_le_row ok.2 (List.mem_of_getElem? y)
        omega
      | succ i =>
        simp only [List.getElem?_cons_succ] at x
        exact ih ok.2 x y (Nat.lt_of_succ_lt_succ ij)

theorem source_mark_order_separates_distinct_owners {f : File} {a b : Mark}
    (sc : SyntaxScope f) (ha : SourceOrigin f a) (hb : SourceOrigin f b)
    (ij : a.owner < b.owner) :
    a.span.endByte+2 ≤ b.span.startByte := by
  have asub := source_mark_inside_original_owner sc ha
  have bsub := source_mark_inside_original_owner sc hb
  obtain ⟨ar,ap,ao,_,ae⟩ := ha
  obtain ⟨br,bp,bo,_,be⟩ := hb
  unfold SyntaxScope scopeCheck rowsRead at sc
  simp only [Bool.and_eq_true_iff] at sc
  have sep := read_positions_separate_rows sc.1.2 ao bo ij
  have aowner : a.ownerSpan = ar.span := congrArg Mark.ownerSpan ae
  have bowner : b.ownerSpan = br.span := congrArg Mark.ownerSpan be
  rw [← aowner, ← bowner] at sep
  omega

def RelativeContainment (p : Part) : Prop :=
  match p.enclosure with
  | none => True
  | some (l,t) => l.utf8ByteSize ≤ p.lead.utf8ByteSize ∧
      p.lead.utf8ByteSize + p.token.utf8ByteSize ≤ l.utf8ByteSize + t.utf8ByteSize

theorem part_within_lexical_enclosure (s : Stmt) (p : Part) (h : p ∈ parts s) :
    RelativeContainment p := by
  cases s with
  | role d =>
    cases ho : d.out with
    | none => simp [parts,ho] at h
    | some _ =>
      simp only [parts,ho,List.mem_singleton] at h
      subst p
      trivial
  | impl d =>
    simp only [parts,List.mem_append] at h
    rcases h with h | h
    · cases hw : d.whereClause with
      | none => simp [hw] at h
      | some w =>
        simp only [hw,partsOfWhere,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h <;> subst p
        · trivial
        all_goals simp only [RelativeContainment,argText,String.utf8ByteSize_append]
        all_goals omega
    · cases ho : d.output with
      | none => simp [ho] at h
      | some o =>
        simp only [ho,partsOfOutput,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h <;> subst p
        · trivial
        · simp only [RelativeContainment,String.utf8ByteSize_append]
          omega
  | enum _ _ => simp [parts] at h
  | recursive _ => simp [parts] at h
  | call _ => simp [parts] at h

theorem lexical_enclosure_really_contains_token {f : File} {m : Mark}
    (sc : SyntaxScope f) (h : SourceOrigin f m) :
    m.enclosure.startByte ≤ m.span.startByte ∧ m.span.endByte ≤ m.enclosure.endByte := by
  have allIn := source_mark_inside_original_owner sc h
  obtain ⟨row,p,_,mem,eq⟩ := h
  have rel := part_within_lexical_enclosure row.value p mem
  cases ep : p.enclosure with
  | none =>
    have parent : m.enclosure = m.ownerSpan := by
      calc
        _ = (markOf m.owner row p).enclosure := congrArg Mark.enclosure eq
        _ = (markOf m.owner row p).ownerSpan := by simp [markOf,ep]
        _ = _ := (congrArg Mark.ownerSpan eq).symm
    rw [parent]
    exact ⟨allIn.1,allIn.2.2.1⟩
  | some pair =>
    obtain ⟨l,t⟩ := pair
    simp only [RelativeContainment,ep] at rel
    have bound (i : Nat) :
        (markOf i row p).enclosure.startByte ≤ (markOf i row p).span.startByte ∧
        (markOf i row p).span.endByte ≤ (markOf i row p).enclosure.endByte := by
      simp only [markOf,ep,Option.map_some,Option.getD_some,spanAt]
      omega
    exact eq.symm ▸ bound m.owner

/-- The entire where-RHS path is read from one authored statement, not
assembled from matching text under different declarations. -/
theorem where_rhs_has_exact_same_owner_chain {f : File} {m : Mark}
    (sc : SyntaxScope f) (h : SourceOrigin f m) (site : m.site = .whereRhs) :
    ∃ field tail clause,
      ExactOrigin f field ∧ ExactOrigin f tail ∧ ExactOrigin f clause ∧
      field.owner = m.owner ∧ tail.owner = m.owner ∧ clause.owner = m.owner ∧
      field.site = .whereArg ∧ tail.site = .whereTail ∧ clause.site = .whereClause ∧
      field.span = m.enclosure ∧ tail.span = field.enclosure ∧ clause.span = tail.enclosure := by
  obtain ⟨arg,ae,ao,_,ak,aspan⟩ := exact_origin_has_parent sc h (k:=.whereArg) (by rw [site]; rfl)
  obtain ⟨tail,te,too,_,tk,tspan⟩ :=
    exact_origin_has_parent sc ae.1 (k:=.whereTail) (by rw [ak]; rfl)
  obtain ⟨cl,ce,co,_,ck,cspan⟩ :=
    exact_origin_has_parent sc te.1 (k:=.whereClause) (by rw [tk]; rfl)
  exact ⟨arg,tail,cl,ae,te,ce,ao,too.trans ao,co.trans (too.trans ao),ak,tk,ck,aspan,tspan,cspan⟩

def checkCstPair (f : File) (m : Mark) (raw : Span) : Bool :=
  checkOrigin f m && decide (raw = rawSpanFor m)

theorem check_cst_pair_iff_authored_and_raw {f : File} {m : Mark} {raw : Span}
    (sc : SyntaxScope f) :
    checkCstPair f m raw = true ↔
      ExactOrigin f m ∧ raw = rawSpanFor m ∧
        readBytes f.text raw = (rawSpelling m).toByteArray := by
  simp only [checkCstPair,Bool.and_eq_true_iff,decide_eq_true_eq,check_origin_iff_exact]
  constructor
  · rintro ⟨h,hr⟩
    exact ⟨h,hr,hr.symm ▸ source_origin_raw_bytes sc h.1⟩
  · exact fun h => ⟨h.1,h.2.1⟩

theorem canonical_where_raw_is_not_the_trimmed_span {f : File} {m : Mark}
    (h : SourceOrigin f m) (tag : m.site = .whereRhs) :
    rawSpanFor m ≠ m.span := by
  obtain ⟨r,p,_,hm,eq⟩ := h
  have pt : p.site = .whereRhs := (congrArg Mark.site eq).symm.trans tag
  obtain ⟨_,hlen⟩ := where_rhs_lead_ends_in_space hm pt
  have start := congrArg (fun x => x.span.startByte) eq
  change m.span.startByte = r.span.startByte + p.lead.utf8ByteSize at start
  have v : " ".utf8ByteSize = 1 := rfl
  simp only [hlen,String.utf8ByteSize_append,v] at start
  intro agree
  have bad := congrArg Span.startByte agree
  simp only [rawSpanFor,tag,ite_true] at bad
  omega

/-- For one original owner/site, changing any record data cannot create
a second certificate. No finite enumeration of mutations is needed. -/
theorem different_payload_same_key_is_rejected {f : File} {a b : Mark}
    (sc : SyntaxScope f) (aOk : SourceOrigin f a)
    (owner : a.owner = b.owner) (site : a.site = b.site)
    (changed : a ≠ b) : checkOrigin f b = false := by
  cases hc : checkOrigin f b with
  | false => rfl
  | true =>
    exact False.elim (changed (origins_unique_at_owner_and_site aOk
      ((check_origin_iff_source_when_scoped sc).mp hc) owner site))

/-- A certificate's exact bytes cannot keep their same file span while
being reassigned to a different original statement ordinal. -/
theorem same_span_different_original_owner_is_rejected {f : File} {a b : Mark}
    (sc : SyntaxScope f) (aOk : SourceOrigin f a) (owners : a.owner ≠ b.owner)
    (pressure : a.span = b.span) : checkOrigin f b = false := by
  cases hc : checkOrigin f b with
  | false => rfl
  | true =>
    have bOk := (check_origin_iff_source_when_scoped sc).mp hc
    have aBounds := source_mark_inside_original_owner sc aOk
    have sameStart := congrArg Span.startByte pressure
    have sameEnd := congrArg Span.endByte pressure
    rcases Nat.lt_or_gt_of_ne owners with ab | ba
    · have apart := source_mark_order_separates_distinct_owners sc aOk bOk ab
      omega
    · have apart := source_mark_order_separates_distinct_owners sc bOk aOk ba
      omega

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1
