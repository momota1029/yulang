import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteRows623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteLines623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

theorem parse_role_lines623 (r : Role) (h : Row.lexical (.role r) = true) :
    parseRole ("role " ++ r.name ++ " 'x:") (roleLines623 r).tail = some (.role r) := by
  have hh : names ([r.name,r.method,r.returns] ++ r.assoc.toList) = true := h
  have ⟨hn,hm,hr,ho⟩ :
      identifier r.name = true ∧ identifier r.method = true ∧ identifier r.returns = true ∧
        names r.assoc.toList = true := by
    simpa [names,Bool.and_eq_true,and_assoc] using hh
  have methodFrame : "    our x." ++ r.method ++ ": () -> " ++ r.returns =
      "    our x." ++ (r.method ++ ": () -> " ++ r.returns) := by simp [String.append_assoc]
  have sp := split2_clean_tokens623 ':' [' ','(',')',' ','-','>',' '] r.method r.returns ": () -> " rfl
    (by avoidChar623) (by avoidChar623)
  cases ea : r.assoc with
  | none =>
    simp [roleLines623,ea,parseRole,unframe_append623,unframe_only_prefix623,methodFrame,sp,ident,hn,hm,hr]
    cases r <;> simp_all
  | some a =>
    have ha : identifier a = true := by simpa [ea,names] using ho
    simp [roleLines623,ea,parseRole,unframe_append623,unframe_only_prefix623,methodFrame,sp,ident,hn,hm,hr,ha]
    cases r <;> simp_all

theorem starts_within_prefix623 (a needle rest : String)
    (h : needle.toList.length ≤ a.toList.length) :
    (a ++ rest).startsWith needle = a.startsWith needle := by
  simp only [starts_reflect,charStarts,String.toList_append,List.take_append_of_le_length h]

theorem starts_after_fixed_prefix623 (a needle rest : String)
    (h : needle.toList.length ≤ a.toList.length) (hn : a.startsWith needle = false) :
    (a ++ rest).startsWith needle = false :=
  (starts_within_prefix623 a needle rest h).trans hn

theorem clause_line_starts623 (c : Clause) : c.emit.startsWith "    where " = true := by
  have h : c.emit = "    where " ++ ("'" ++ c.binder ++ ": " ++ c.role ++
      "(" ++ c.outName ++ " = " ++ c.expectation.emit ++ ")") := by
    simp [Clause.emit,String.append_assoc] <;> rfl
  rw [h,starts_append623]

theorem parse_clauses_emit623 (xs : List Clause) (h : xs.all Clause.lexical = true) :
    (xs.map Clause.emit).mapM parseClause = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ : x.lexical = true ∧ xs.all Clause.lexical = true := by simpa using h
    simp [List.mapM_cons,clause_emit_roundtrip623 x hx,ih ht]

def implMethodLine623 (m : String) (b : Body) := "    our x." ++ m ++ " u = " ++ b.emit
def outLine623 (o : String × Rhs) := "    type " ++ o.1 ++ " = " ++ o.2.emit

theorem impl_tail_lines623 (d : Imp) :
    (implLines623 d).tail =
      d.children.map Clause.emit ++ (d.output.toList.map outLine623 ++ [implMethodLine623 d.method d.body]) := by
  simp [implLines623,outLine623,implMethodLine623,List.append_assoc]

private theorem parsed_impl_fields623 (m : String) (bb : Body) (hm : identifier m = true)
    (hb : bb.lexical623 = true) :
    (do
      let (x,s) ← splitFirst (← unframe (implMethodLine623 m bb) "    our x." "") " u = "
      let a ← ident x
      let b ← parseBody s
      return (a,b)) = some (m,bb) :=
  impl_method_line_roundtrip623 hm hb

theorem impl_lexical_fields623 (d : Imp) (h : Row.lexical (.impl d) = true) :
      identifier d.role = true ∧ identifier d.method = true ∧
      (match d.head with | .named n | .listVar n => identifier n) = true ∧
      d.body.lexical623 = true ∧ d.children.length ≤ 2 ∧
      d.children.all Clause.lexical = true ∧
      (d.output.elim true fun (n,r) => identifier n && r.names) = true := by
  have hx : (names [d.role,d.method,(match d.head with | .named n | .listVar n => n)] &&
      d.body.lexical623 && decide (d.children.length ≤ 2) &&
        d.children.all Clause.lexical &&
        (d.output.elim true fun (n,r) => identifier n && r.names)) = true := h
  simp only [names,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  rcases hx with ⟨⟨⟨⟨⟨hn,hm,hh⟩,hb⟩,ht⟩,hc⟩,ho⟩
  refine ⟨hn,hm,?_,hb,ht,hc,ho⟩
  cases e : d.head <;> simpa [e] using hh
set_option maxHeartbeats 1000000 in
theorem parse_impl_lines623 (d : Imp) (h : Row.lexical (.impl d) = true) :
    parseImpl ("impl " ++ d.role ++ " " ++ d.head.emit ++ ":") (implLines623 d).tail = some (.impl d) := by
  have ⟨hn,hm,hh,hb,ht,hc,ho⟩ :
      identifier d.role = true ∧ identifier d.method = true ∧
      (match d.head with | .named n | .listVar n => identifier n) = true ∧
      d.body.lexical623 = true ∧ d.children.length ≤ 2 ∧
      d.children.all Clause.lexical = true ∧
      (d.output.elim true fun (n,r) => identifier n && r.names) = true := impl_lexical_fields623 d h
  rw [impl_tail_lines623]
  let hs := d.role ++ " " ++ d.head.emit
  have hdr : "impl " ++ d.role ++ " " ++ d.head.emit ++ ":" = "impl " ++ hs ++ ":" := by
    simp [hs,String.append_assoc]
  have he : (splitAll hs " ").headD "" = d.role := by
    have f := splitAll_after_clean_token623 ' ' [] d.role d.head.emit " " rfl (by avoidChar623)
    change (splitAll (d.role ++ " " ++ d.head.emit) " ").headD "" = _
    rw [f]
    rfl
  have hf : unframe hs (d.role ++ " ") "" = some d.head.emit :=
    unframe_only_prefix623 (d.role ++ " ") d.head.emit
  let p := fun x : String => x.startsWith "    where "
  have trueWhere : ∀ x ∈ d.children.map Clause.emit, p x = true := by
    rintro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact clause_line_starts623 y
  let tail := d.output.toList.map outLine623 ++ [implMethodLine623 d.method d.body]
  have noWhereM : p (implMethodLine623 d.method d.body) = false := by
    change ("    our x." ++ d.method ++ " u = " ++ d.body.emit).startsWith "    where " = false
    simp only [String.append_assoc]
    rw [starts_reflect]
    unfold charStarts
    rw [String.toList_append]
    rfl
  have noWhereO (o : String × Rhs) : p (outLine623 o) = false := by
    change ("    type " ++ o.1 ++ " = " ++ o.2.emit).startsWith "    where " = false
    simp only [String.append_assoc]
    rw [starts_reflect]
    unfold charStarts
    rw [String.toList_append]
    rfl
  have ht0 : tail.takeWhile p = [] := by
    cases e : d.output <;> simp [tail,e,noWhereM,noWhereO]
  have take : (d.children.map Clause.emit ++ tail).takeWhile p = d.children.map Clause.emit := by
    rw [List.takeWhile_append_of_pos trueWhere,ht0,List.append_nil]
  have drop : (d.children.map Clause.emit ++ tail).drop (d.children.map Clause.emit).length = tail :=
    List.drop_append_length
  have len : ¬ (d.children.map Clause.emit).length > 2 := by simp; omega
  have hhparse := head_emit_roundtrip623 d.head hh
  have hcs := parse_clauses_emit623 d.children hc
  have hmethod : unframe (implMethodLine623 d.method d.body) "    our x." "" =
      some (d.method ++ " u = " ++ d.body.emit) := by
    unfold implMethodLine623
    rw [show "    our x." ++ d.method ++ " u = " ++ d.body.emit =
      "    our x." ++ (d.method ++ " u = " ++ d.body.emit) by simp [String.append_assoc]]
    apply unframe_only_prefix623
  have hsplit := splitFirst_after_clean_token623 ' ' ['u',' ','=',' '] d.method d.body.emit " u = " rfl
    (by avoidChar623)
  have hp := body_emit_roundtrip623 d.body hb
  rw [hdr]
  change parseImpl ("impl " ++ hs ++ ":") (d.children.map Clause.emit ++ tail) = _
  simp only [parseImpl,unframe_append623,Option.bind_eq_bind,Option.bind_some,he,ident,hn,ite_true,
    hf,hhparse,show (d.children.map Clause.emit ++ tail).takeWhile
      (fun x => x.startsWith "    where ") = _ from take,len,ite_false,hcs,drop]
  cases eo : d.output with
  | none =>
    simp [tail,eo,hmethod,hsplit,hp,hm]
    cases d <;> simp_all only []
  | some o =>
    obtain ⟨n,v⟩ := o
    obtain ⟨hn',hv⟩ : identifier n = true ∧ v.names = true := by simpa [eo] using ho
    have frame : unframe (outLine623 (n,v)) "    type " "" = some (n ++ " = " ++ v.emit) := by
      unfold outLine623
      rw [show "    type " ++ (n,v).1 ++ " = " ++ (n,v).2.emit =
        "    type " ++ (n ++ " = " ++ v.emit) by simp [String.append_assoc]]
      apply unframe_only_prefix623
    have os := split2_clean_tokens623 ' ' ['=',' '] n v.emit " = " rfl (by avoidChar623) (by avoidChar623)
    simp [tail,eo,frame,os,rhs_emit_roundtrip623 v hv,hn',hmethod,hsplit,hp,hm]
    cases d <;> simp_all only []

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
