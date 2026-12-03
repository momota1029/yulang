import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Tape595

/-! Decode just the two literal RHS forms from checked original bytes.
The complete original statement decoder remains a separate step. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located word)

def rhsWord : TypePiece → Prop
  | .named s | .outVar s => word s = true

def readRhsLiteral (s : String) : Option TypePiece :=
  match s.toList with
  | [] => none
  | a :: tail =>
    if a = '\'' then
      let suffix := String.ofList tail
      if word suffix then some (.outVar suffix) else none
    else if word s then some (.named s) else none

theorem string_from_its_own_bytes (s : String) : String.fromUTF8? s.toByteArray = some s := by
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  exact congrArg some (String.toByteArray_inj.mp rfl)

theorem read_literal_decodes_spelling {v : TypePiece} (ok : rhsWord v) :
    readRhsLiteral v.spell = some v := by
  cases v with
  | named n =>
    change word n = true at ok
    cases ht : n.toList with
    | nil => simp [word,ht] at ok
    | cons c cs =>
      have cne : c ≠ '\'' := by
        intro eq
        subst c
        have test : '\''.isAlpha = false := rfl
        simp [word,ht,test] at ok
      simp [readRhsLiteral,TypePiece.spell,ht,cne,ok]
  | outVar n =>
    change word n = true at ok
    have apos : "'".toList = ['\''] := rfl
    simp [readRhsLiteral,TypePiece.spell,String.toList_append,apos,ok]

def authoredRhs (s : Stmt) (site : Site) : Option TypePiece :=
  match s,site with
  | .impl d,.whereRhs => d.whereClause.map Where.expected
  | .impl d,.implRhs => d.output.map Output.rhs
  | _,_ => none

def isRhs (k : Site) : Bool := decide (k = .whereRhs ∨ k = .implRhs)

theorem part_has_rhs_payload (s : Stmt) (p : Part) (h : p ∈ parts s) :
    (authoredRhs s p.site).map TypePiece.spell = if isRhs p.site then some p.token else none := by
  cases s with
  | role d =>
    cases out : d.out with
    | none => simp [parts,out] at h
    | some n =>
      simp only [parts,out,List.mem_singleton] at h
      subst p
      rfl
  | impl d =>
    simp only [parts,List.mem_append] at h
    rcases h with h | h
    · cases w : d.whereClause with
      | none => simp [w] at h
      | some x =>
        simp only [w,partsOfWhere,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h <;> subst p <;> simp [authoredRhs,isRhs,w]
    · cases w : d.output with
      | none => simp [w] at h
      | some x =>
        simp only [w,partsOfOutput,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h <;> subst p <;> simp [authoredRhs,isRhs,w]
  | enum _ _ => simp [parts] at h
  | recursive _ => simp [parts] at h
  | call _ => simp [parts] at h

theorem syntax_scope_checks_original_statement {f : File} {r : Located Stmt} {i : Nat}
    (sc : SyntaxScope f) (loc : f.rows[i]? = some r) : scopedStmt f i r.value = true := by
  unfold SyntaxScope scopeCheck grammarCheck at sc
  simp only [Bool.and_eq_true_iff] at sc
  exact List.all_eq_true.mp sc.2.2 (r,i) (List.mk_mem_zipIdx_iff_getElem?.mpr loc)

theorem canonical_enum_name_is_word {f : File} {n : String}
    (sc : SyntaxScope f) (seen : n ∈ enumNames f) : word n = true := by
  unfold enumNames at seen
  obtain ⟨row,mem,read⟩ := List.mem_filterMap.mp seen
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp mem
  have h := syntax_scope_checks_original_statement sc loc
  cases v : row.value with
  | enum x y =>
    simp only [v,Option.some.injEq] at read
    subst n
    simp only [v,scopedStmt,Bool.and_eq_true_iff] at h
    exact h.1
  | impl _ => simp [v] at read
  | role _ => simp [v] at read
  | recursive _ => simp [v] at read
  | call _ => simp [v] at read

theorem scoped_where_rhs_is_word {f : File} {d : Impl} {w : Where}
    (sc : SyntaxScope f) (passes : scopedWhere f d w = true) :
    rhsWord w.expected := by
  unfold scopedWhere at passes
  cases hd : d.head with
  | named => simp [hd] at passes
  | list v =>
    simp only [hd,Bool.and_eq_true_iff] at passes
    have good := passes.1.1.2
    cases eq : w.expected with
    | named n =>
      apply canonical_enum_name_is_word sc
      simpa [eq,validClosed] using good
    | outVar n =>
      simp only [eq,Bool.and_eq_true_iff] at good
      exact good.1

theorem syntax_scope_rhs_has_valid_word {f : File} {r : Located Stmt} {i : Nat}
    {k : Site} {v : TypePiece} (sc : SyntaxScope f) (loc : f.rows[i]? = some r)
    (h : authoredRhs r.value k = some v) : rhsWord v := by
  have enter := syntax_scope_checks_original_statement sc loc
  cases expr : r.value with
  | enum _ _ => simp [expr,authoredRhs] at h
  | role _ => simp [expr,authoredRhs] at h
  | recursive _ => simp [expr,authoredRhs] at h
  | call _ => simp [expr,authoredRhs] at h
  | impl d =>
    simp only [expr,scopedStmt,scopedImpl,Bool.and_eq_true_iff] at enter
    cases k <;> simp only [expr,authoredRhs] at h <;> try contradiction
    · cases eq : d.whereClause with
      | none => simp [eq] at h
      | some w =>
        have val : w.expected = v := by simpa [eq] using h
        rw [←val]
        apply scoped_where_rhs_is_word sc (d:=d)
        simpa only [eq] using enter.1.2
    · cases eq : d.output with
      | none => simp [eq] at h
      | some o =>
        have val : o.rhs = v := by simpa [eq] using h
        rw [←val]
        have fin := enter.2
        simp only [eq,Bool.and_eq_true_iff] at fin
        cases vv : o.rhs with
        | named n =>
          apply canonical_enum_name_is_word sc
          simpa [vv] using fin.2
        | outVar n =>
          have allowed : permittedBinder d n = true := by simpa only [vv] using fin.2
          cases hw : d.whereClause with
          | none => simp [permittedBinder,hw] at allowed
          | some w =>
            have hwval : w.expected = .outVar n := by simpa [permittedBinder,hw,beq_iff_eq] using allowed
            have read := scoped_where_rhs_is_word sc (d:=d) (w:=w)
              (by simpa only [hw] using enter.1.2)
            rwa [hwval] at read

def decodeOriginalRhs (f : File) (m : Mark) : Option TypePiece := do
  if checkOrigin f m && isRhs m.site then
    let txt ← String.fromUTF8? (readBytes f.text m.span)
    readRhsLiteral txt
  else none

theorem decode_original_rhs_at_certified_site {f : File} {m : Mark}
    (sc : SyntaxScope f) (source : SourceOrigin f m) :
    decodeOriginalRhs f m = ((f.rows[m.owner]?).bind fun r => authoredRhs r.value m.site) := by
  have accepted := (check_origin_iff_source_when_scoped sc).mpr source
  have byte := source_origin_reads_original_bytes sc source
  obtain ⟨row,p,loc,mem,eq⟩ := source
  have tag : m.site = p.site := congrArg Mark.site eq
  have tok : m.token = p.token := congrArg Mark.token eq
  have payload := part_has_rhs_payload row.value p mem
  rw [←tag,←tok] at payload
  unfold decodeOriginalRhs
  rw [loc,accepted,Bool.true_and]
  cases k : isRhs m.site with
  | false =>
    rw [k] at payload
    cases a : authoredRhs row.value m.site with
    | none => simp [a]
    | some t => simp [a] at payload
  | true =>
    rw [k] at payload
    cases a : authoredRhs row.value m.site with
    | none => simp [a] at payload
    | some t =>
      have wt : rhsWord t := syntax_scope_rhs_has_valid_word sc loc a
      have spelling : t.spell = m.token := by simpa [a] using payload
      rw [←spelling] at byte
      simp [byte,string_from_its_own_bytes,read_literal_decodes_spelling wt,a]

theorem decode_original_rhs_iff {f : File} {m : Mark} {v : TypePiece}
    (sc : SyntaxScope f) :
    decodeOriginalRhs f m = some v ↔ SourceOrigin f m ∧
      (f.rows[m.owner]?.bind fun r => authoredRhs r.value m.site) = some v := by
  by_cases source : SourceOrigin f m
  · rw [decode_original_rhs_at_certified_site sc source]
    exact ⟨fun h => ⟨source,h⟩,And.right⟩
  · have reject : checkOrigin f m = false := by
      cases k : checkOrigin f m with
      | false => rfl
      | true => exact False.elim (source ((check_origin_iff_source_when_scoped sc).mp k))
    simp [decodeOriginalRhs,reject,source]

theorem certified_rhs_has_a_decoded_literal {f : File} {m : Mark}
    (sc : SyntaxScope f) (h : SourceOrigin f m) (tag : isRhs m.site = true) :
    ∃ t, decodeOriginalRhs f m = some t := by
  rw [decode_original_rhs_at_certified_site sc h]
  obtain ⟨r,p,hit,mem,eq⟩ := h
  have k : m.site = p.site := congrArg Mark.site eq
  have prop := part_has_rhs_payload r.value p mem
  rw [← k,tag] at prop
  rw [hit]
  cases a : authoredRhs r.value m.site with
  | none => simp [a] at prop
  | some t => exact ⟨t,a⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1
