import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Grammar600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Head key listKey labelKey)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Clause Declaration Equation OutputBinder)

theorem typed_where_has_exact_original_producer {f : File} {i : Nat} {s : Span}
    {d : Impl} {w : Where} (j : Nat) (scope : SyntaxScope f) (facts : LocalGrammar f d)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (hw : d.whereClause = some w) :
    ∃ c bs, typedWhere f ⟨j,i,s,d⟩ w = some (c,bs) ∧
      WrittenWhere f i s d [c] bs := by
  obtain ⟨k,r,look,role,hasOut⟩ := facts.whereRole w hw
  obtain ⟨p,what,typed⟩ := literal_pattern_reads_written_piece f i w.expected
    (fun n hn => facts.whereClosed w n hw hn)
  let clauseStart := (spanAt s (implLead d) (whereText w)).startByte
  let eqStart := (whereOutputSpan d s w).startByte
  let e : Equation := ⟨eqStart,labelKey w.outName,p⟩
  let c : Clause := ⟨clauseStart,key k,[.var (key i)],[e]⟩
  let bs : List OutputBinder := match w.expected with
    | .named _ => []
    | .outVar _ => [⟨key i+1,clauseStart,eqStart⟩]
  refine ⟨c,bs,?_,?_⟩
  · simp [typedWhere,look,what,c,e,bs,clauseStart,eqStart,outBinder] <;> rfl
  · rw [WrittenWhere,hw]
    exact ⟨k,r,c,e,role,hasOut,rfl,rfl,rfl,
      where_clause_id_is_exact_original_token_start scope loc hw,rfl,rfl,typed,
      where_equation_id_is_exact_original_token_start scope loc hw,rfl⟩

def assocTranslation (f : File) (i : Nat) (s : Span) (d : Impl) :
    Option (List Equation) :=
  match d.output with
  | none => some []
  | some o =>
    (literalPattern f i o.rhs).map fun p => [⟨(outputRhsSpan d s o).startByte,labelKey o.name,p⟩]

theorem associated_translation_has_exact_original_equation {f : File} {i : Nat}
    {s : Span} {d : Impl} (scope : SyntaxScope f) (facts : LocalGrammar f d)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt)) :
    ∃ es, assocTranslation f i s d = some es ∧ WrittenAssociated f i s d es := by
  cases ho : d.output with
  | none => exact ⟨[],by simp [assocTranslation,ho],by simp [WrittenAssociated,ho]⟩
  | some o =>
    obtain ⟨p,got,written⟩ := literal_pattern_reads_written_piece f i o.rhs
      (fun n hn => facts.associatedClosed o n ho hn)
    let e : Equation := ⟨(outputRhsSpan d s o).startByte,labelKey o.name,p⟩
    refine ⟨[e],by simp [assocTranslation,ho,got,e],?_⟩
    rw [WrittenAssociated,ho]
    exact ⟨e,rfl,rfl,written,impl_equation_id_is_exact_original_token_start scope loc ho⟩

private theorem typedDecl_reassemble (f : File) (i j : Nat) (s : Span) (d : Impl)
    (k : Nat) (h : Pattern) (cs : List Clause) (bs : List OutputBinder) (es : List Equation)
    (rk : roleAtName f d.role = some k) (hh : ordinaryPattern f i d.head = some h)
    (ha : assocTranslation f i s d = some es)
    (hw : (match d.whereClause with
      | none => some ([],[])
      | some w => (typedWhere f ⟨j,i,s,d⟩ w).map (fun (c,b) => ([c],b))) =
        some (cs,bs)) :
    typedDecl f ⟨j,i,s,d⟩ = some ⟨key i,key k,[h],cs,es,bs⟩ := by
  cases hc : d.whereClause with
  | none =>
    simp [hc] at hw
    rcases hw with ⟨rfl,rfl⟩
    cases ho : d.output with
    | none =>
      simp [assocTranslation,ho] at ha
      subst es
      simp [typedDecl,rk,hh,ho,hc]
    | some o =>
      cases hv : literalPattern f i o.rhs with
      | none => simp [assocTranslation,ho,hv] at ha
      | some p =>
        simp [assocTranslation,ho,hv] at ha
        subst es
        simp [typedDecl,rk,hh,ho,hc,hv]
  | some w =>
    cases ht : typedWhere f ⟨j,i,s,d⟩ w with
    | none => simp [hc,ht] at hw
    | some pair =>
      obtain ⟨cl,b⟩ := pair
      simp [hc,ht] at hw
      rcases hw with ⟨rfl,rfl⟩
      cases ho : d.output with
      | none =>
        simp [assocTranslation,ho] at ha
        subst es
        simp [typedDecl,rk,hh,ho,hc,ht]
      | some o =>
        cases hv : literalPattern f i o.rhs with
        | none => simp [assocTranslation,ho,hv] at ha
        | some p =>
          simp [assocTranslation,ho,hv] at ha
          subst es
          simp [typedDecl,rk,hh,ho,hc,ht,hv]

theorem typed_decl_is_total_at_every_original_impl {f : File} {i j : Nat}
    {s : Span} {d : Impl} (scope : SyntaxScope f)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt)) :
    ∃ td, typedDecl f ⟨j,i,s,d⟩ = some td ∧ WrittenDeclaration f i s d td := by
  have facts := grammar_supplies_all_local_names_and_shapes scope (written_impl_is_scoped scope loc)
  obtain ⟨k,r,look,role,meth,hasOut⟩ := facts.role
  obtain ⟨p,gp,hp⟩ := ordinary_pattern_reads_written_head facts i
  obtain ⟨es,ge,he⟩ := associated_translation_has_exact_original_equation scope facts loc
  cases hw : d.whereClause with
  | none =>
    refine ⟨⟨key i,key k,[p],[],es,[]⟩,
      typedDecl_reassemble f i j s d k p [] [] es look gp ge (by simp [hw]),?_⟩
    exact ⟨k,r,p,role,meth,hasOut,rfl,rfl,rfl,hp,by simp [WrittenWhere,hw],he⟩
  | some w =>
    obtain ⟨cl,bs,get,seen⟩ := typed_where_has_exact_original_producer j scope facts loc hw
    refine ⟨⟨key i,key k,[p],[cl],es,bs⟩,
      typedDecl_reassemble f i j s d k p [cl] bs es look gp ge (by simp [hw,get]),?_⟩
    exact ⟨k,r,p,role,meth,hasOut,rfl,rfl,rfl,hp,seen,he⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
