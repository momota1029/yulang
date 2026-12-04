import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Lines628
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119CanonicalDecode623

set_option maxHeartbeats 3000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

private theorem prefixed_nonempty (p s : String) (h : p.toList ≠ []) : (p++s).toList ≠ [] := by
  intro k
  rw [String.toList_append,List.append_eq_nil_iff] at k
  exact h k.1

private theorem method_is_clean (m : String) (b : MethodBody) (hm : identifier m = true)
    (hb : b.lexical = true) : (methodLine m b).toList ≠ [] ∧ '\n' ∉ (methodLine m b).toList := by
  have h := body_no_lf b hb
  unfold methodLine
  simp only [String.append_assoc]
  exact ⟨prefixed_nonempty _ _ (by decide),by avoidChar623⟩

private theorem new_assoc_clean (n : String) (r : TyRhs) (nOk : identifier n = true)
    (rOk : r.lexical = true) : (assocLine n r).toList ≠ [] ∧ '\n' ∉ (assocLine n r).toList := by
  have h := ty_no_lf r rOk
  unfold assocLine assocPrefix
  simp only [String.append_assoc]
  exact ⟨prefixed_nonempty _ _ (by decide),by avoidChar623⟩

private theorem role_clean (r : RoleDecl) (h : r.lexical = true) : CleanLines623 r.lines := by
  obtain ⟨name,meth,ret,assoc,bod⟩ :
      identifier r.name = true ∧ identifier r.method = true ∧ identifier r.returns = true ∧
      (r.assoc.elim true (fun (a,t) => identifier a && t.elim true identifier)) = true ∧
      (r.defaultBody.elim true (fun (n,b) => identifier n && b.lexical)) = true := by
    simpa [RoleDecl.lexical,names,and_assoc] using h
  intro x mem
  simp only [RoleDecl.lines,List.mem_append,List.mem_singleton] at mem
  rcases mem with ((eq|atAssoc)|eq)|atBody
  · subst x
    unfold RoleDecl.header
    simp only [String.append_assoc]
    exact ⟨prefixed_nonempty _ _ (by decide),by avoidChar623⟩
  · unfold RoleDecl.assocLines at atAssoc
    obtain ⟨⟨a,t⟩,inRole,rfl⟩ := List.mem_map.mp atAssoc
    have row : r.assoc = some (a,t) := by cases hr:r.assoc <;> simp_all
    have hh : identifier a = true ∧ t.elim true identifier = true := by simpa [row] using assoc
    cases t with
    | none => exact ⟨prefixed_nonempty _ _ (by decide),by have := hh.1; avoidChar623⟩
    | some ty => exact new_assoc_clean a (.named ty) hh.1 hh.2
  · subst x
    unfold RoleDecl.signature
    simp only [String.append_assoc]
    exact ⟨prefixed_nonempty _ _ (by decide),by avoidChar623⟩
  · obtain ⟨⟨m,b⟩,inRole,rfl⟩ := List.mem_map.mp atBody
    have row : r.defaultBody = some (m,b) := by cases hr:r.defaultBody <;> simp_all
    have hh : identifier m = true ∧ b.lexical = true := by simpa [row] using bod
    exact method_is_clean _ _ hh.1 hh.2

private theorem impl_clean (d : ImplDecl) (h : d.lexical = true) : CleanLines623 d.lines := by
  obtain ⟨name,head,scope,assoc,bod⟩ :
      identifier d.role = true ∧ identifier (match d.head with | .named x | .listVar x => x) = true ∧
      (d.scope.elim true (fun (a,b) => names [a,b])) = true ∧
      (d.assoc.elim true (fun (a,b) => identifier a && b.lexical)) = true ∧
      (d.methodBody.elim true (fun (n,b) => identifier n && b.lexical)) = true := by
    cases hp : d.head <;> simpa [ImplDecl.lexical,names,and_assoc,hp] using h
  intro x mem
  simp only [ImplDecl.lines,List.mem_append,List.mem_singleton] at mem
  rcases mem with ((eq|atScope)|atAssoc)|atBody
  · subst x
    have noHead : '\n' ∉ d.head.emit.toList := by cases hs:d.head <;> simp_all [Head.emit] <;> avoidChar623
    unfold ImplDecl.header
    simp only [String.append_assoc]
    constructor
    · exact prefixed_nonempty _ _ (by decide)
    · split <;> avoidChar623
  · unfold ImplDecl.scopeLines at atScope
    obtain ⟨⟨a,r⟩,inScope,rfl⟩ := List.mem_map.mp atScope
    have row : d.scope = some (a,r) := by cases hs:d.scope <;> simp_all
    have ⟨ha,hr⟩ : identifier a = true ∧ identifier r = true := by simpa [row,names] using scope
    unfold scopeLine
    simp only [String.append_assoc]
    exact ⟨prefixed_nonempty _ _ (by decide),by avoidChar623⟩
  · unfold ImplDecl.assocLines at atAssoc
    obtain ⟨⟨n,t⟩,inTy,rfl⟩ := List.mem_map.mp atAssoc
    have row : d.assoc = some (n,t) := by cases hs:d.assoc <;> simp_all
    have hh : identifier n = true ∧ t.lexical = true := by simpa [row] using assoc
    exact new_assoc_clean _ _ hh.1 hh.2
  · obtain ⟨⟨m,b⟩,inBody,rfl⟩ := List.mem_map.mp atBody
    have row : d.methodBody = some (m,b) := by cases hs:d.methodBody <;> simp_all
    have hh : identifier m = true ∧ b.lexical = true := by simpa [row] using bod
    exact method_is_clean _ _ hh.1 hh.2

def declaredLines : Decl → List String
  | .enum a t => [Decl.emit (.enum a t)]
  | .role r => r.lines
  | .implementation d => d.lines

theorem all_rendered_lines_are_clean (row : Decl) (h : row.lexical = true) :
    CleanLines623 (declaredLines row) := by
  cases row with
  | enum a t =>
    have ⟨aOk,tOk⟩ : identifier a = true ∧ identifier t = true := by simpa [Decl.lexical,names] using h
    intro l m
    have eq : l = Decl.emit (.enum a t) := List.mem_singleton.mp m
    subst l
    unfold Decl.emit
    simp only [String.append_assoc]
    exact ⟨prefixed_nonempty _ _ (by decide),by avoidChar623⟩
  | role r => exact role_clean r h
  | implementation d => exact impl_clean d h

theorem render_uses_declared_lines (r : Decl) :
    r.emit = String.intercalate "\n" (declaredLines r) := by cases r <;> simp [declaredLines,Decl.emit]

private theorem declared_lines_nonempty (r : Decl) : declaredLines r ≠ [] := by
  cases r <;> simp [declaredLines,RoleDecl.lines,ImplDecl.lines]

theorem parse_decl_render (r : Decl) (h : r.lexical = true) : parseDecl r.emit = some r := by
  have ls := split_lf_lines623 (declaredLines r) (declared_lines_nonempty r) (all_rendered_lines_are_clean r h)
  unfold parseDecl
  rw [render_uses_declared_lines,ls]
  cases r with
  | enum a t =>
    obtain ⟨aOk,tOk⟩ : identifier a = true ∧ identifier t = true := by
      simpa [Decl.lexical,names] using h
    let en := a ++ " = " ++ t
    have split := split2_clean_tokens623 ' ' ['=',' '] a t " = " rfl (by avoidChar623) (by avoidChar623)
    change (if (Decl.enum a t).emit.startsWith "role " then _ else _) = _
    have frame : (Decl.enum a t).emit = "enum " ++ en := by simp [Decl.emit,en,String.append_assoc]
    have yes : (Decl.enum a t).emit.startsWith "enum " = true := by rw [frame]; exact starts_append623 _ _
    have noR : (Decl.enum a t).emit.startsWith "role " = false := by
      rw [frame]; exact starts_after_fixed_prefix623 "enum " "role " _ (by decide) (by rw [starts_reflect]; decide)
    have noI : (Decl.enum a t).emit.startsWith "impl " = false := by
      rw [frame]; exact starts_after_fixed_prefix623 "enum " "impl " _ (by decide) (by rw [starts_reflect]; decide)
    have un : unframe (Decl.enum a t).emit "enum " "" = some en := by rw [frame]; exact unframe_only_prefix623 _ _
    simp [yes,noR,noI,un,show split2 en " = " = _ from split,ident,aOk,tOk]
  | role r =>
    change (if r.header.startsWith "role " then _ else _) = _
    have yes : r.header.startsWith "role " = true := by
      unfold RoleDecl.header
      simp only [String.append_assoc]
      exact starts_append623 _ _
    have read := parse_role_render r h
    simp only [List.append_assoc,List.singleton_append] at read
    simp [yes,read]
  | implementation d =>
    change (if d.header.startsWith "role " then _ else _) = _
    have r0 : d.header.startsWith "role " = false := by
      unfold ImplDecl.header
      simp only [String.append_assoc]
      exact starts_after_fixed_prefix623 "impl " "role " _ (by decide) (by rw [starts_reflect]; decide)
    have yes : d.header.startsWith "impl " = true := by
      unfold ImplDecl.header
      simp only [String.append_assoc]
      exact starts_append623 _ _
    have run := parse_impl_render d h
    simp only [implTail,List.append_assoc] at run
    simp [r0,yes,run]

private theorem declared_list_decodes (ds : List Decl) (h : ds.all Decl.lexical = true) :
    (ds.map Decl.emit).mapM parseDecl = some ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    have ⟨hx,hxs⟩ : x.lexical = true ∧ xs.all Decl.lexical = true := by simpa using h
    simp [List.mapM_cons,parse_decl_render x hx,ih hxs]

theorem canonical_source_decodes {bytes : ByteArray} {q : Nat} {f : Document}
    (h : Canonical bytes q f) : I122.decode bytes = some f := by
  obtain ⟨eq,_,lex,pLex,qLex⟩ := h
  let cs := String.intercalate "\n" [f.producer.emit,f.consumer.emit]
  let bs := f.decls.map Decl.emit ++ [cs]
  have render : f.emit = String.intercalate "\n\n" bs ++ "\n" := rfl
  have cClean : CleanLines623 [f.producer.emit,f.consumer.emit] := by
    intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact call_clean_line623 _ pLex
    · exact call_clean_line623 _ qLex
  have clean : ∀ s ∈ bs, CleanBlock622 s.toList := by
    intro s mem
    simp only [bs,List.mem_append,List.mem_singleton] at mem
    rcases mem with d | rfl
    · obtain ⟨row,inD,rfl⟩ := List.mem_map.mp d
      rw [render_uses_declared_lines]
      exact cleanBlock_of_lines623 _ (all_rendered_lines_are_clean row (List.all_eq_true.mp lex row inD))
    · exact cleanBlock_of_lines623 _ cClean
  have text : String.fromUTF8? bytes = some f.emit := by rw [eq]; exact S1.string_from_its_own_bytes _
  have frame : unframe f.emit "" "\n" = some (String.intercalate "\n\n" bs) := by
    rw [render]
    exact trailing_lf_frames622 _
  have blocks := split_all_good_blocks622 bs (by simp [bs]) clean
  have tail : bs.reverse = cs :: (f.decls.map Decl.emit).reverse := by simp [bs]
  have lines : splitAll cs "\n" = [f.producer.emit,f.consumer.emit] :=
    split_lf_lines623 _ (by simp) cClean
  unfold I122.decode
  simp only [text,Option.bind_eq_bind,Option.bind_some,frame,blocks,tail,List.reverse_reverse,
    declared_list_decodes f.decls lex,lines,call_emit_roundtrip623 f.producer pLex,
    call_emit_roundtrip623 f.consumer qLex]
  cases f
  simp

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
