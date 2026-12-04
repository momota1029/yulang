import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialRoleIngress632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 7500
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def fixedLegacyLines632 : Decl629 → List String := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "lines"

theorem legacy_lines_clean632 : ∀ d, declLex d = true → CleanLines623 (fixedLegacyLines632 d) := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "cleanLines"

theorem legacy_spells_lines632 : ∀ d, d.emit = String.intercalate "\n" (fixedLegacyLines632 d) := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "emits_lines"

private theorem nonempty_prefix632 : ∀ pref tail : String, pref.toList ≠ [] → (pref++tail).toList ≠ [] := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "not_empty_prefix"

private theorem body_no_lf632 : ∀ b, bodyLex b = true → '\n' ∉ b.emit.toList := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "body_no_lf"

private theorem type_line_clean632 :
    ∀ p : String × Option String, (identifier p.1 && p.2.elim true identifier) = true →
      (typeLine p).toList ≠ [] ∧ '\n' ∉ (typeLine p).toList := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "cleanType"

private theorem out_line_clean632 :
    ∀ p : String × Rhs629, outLex p = true → (outLine p).toList ≠ [] ∧ '\n' ∉ (outLine p).toList := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "cleanOut"

private theorem no_lf_intercalate632 (sep : String) (hsep : '\n' ∉ sep.toList)
    (ss : List String) (hs : ∀ s ∈ ss,'\n' ∉ s.toList) :
    '\n' ∉ (String.intercalate sep ss).toList := by
  induction ss with
  | nil => simp
  | cons a ts ih =>
    cases ts with
    | nil =>
      rw [String.intercalate_singleton]
      exact hs a List.mem_cons_self
    | cons b bs =>
      rw [String.intercalate_cons_cons,String.toList_append,String.toList_append]
      have ha := hs a List.mem_cons_self
      have ht := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
      simp only [List.mem_append,not_or,ha,ht,hsep,and_self,not_false_eq_true]

theorem pat_no_lf632 (p : Pat) (h : p.lex = true) : '\n' ∉ p.emit.toList := by
  induction p with
  | var n =>
    have hn : identifier n = true := h
    unfold Pat.emit
    avoidChar623
  | nominal n =>
    exact identifier_avoids623 h '\n' (by decide)
  | list p ih =>
    have hp := ih h
    unfold Pat.emit
    avoidChar623
  | record f p ih =>
    have ⟨hf,hh⟩ : identifier f = true ∧ p.lex = true := by simpa [Pat.lex] using h
    have hp := ih hh
    unfold Pat.emit
    avoidChar623

private theorem arg_no_lf632 (a : WrittenArg) (h : a.lex = true) : '\n' ∉ a.emit.toList := by
  cases a with
  | atom n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by simpa [WrittenArg.lex,names] using h
    simp only [WrittenArg.emit]
    avoidChar623
  | direct c n | listed c n =>
    have ⟨hc,hn⟩ : identifier c = true ∧ identifier n = true := by simpa [WrittenArg.lex,names] using h
    simp only [WrittenArg.emit]
    avoidChar623
  | record f c n =>
    have ⟨hf,hc,hn⟩ : identifier f = true ∧ identifier c = true ∧ identifier n = true := by
      simpa [WrittenArg.lex,names,and_assoc] using h
    simp only [WrittenArg.emit]
    avoidChar623

theorem clean_call2_line632 (c : Call2)
    (h : (names [c.name,c.method] && c.first.lex && c.second.lex) = true) :
    c.emit.toList ≠ [] ∧ '\n' ∉ c.emit.toList := by
  have ⟨⟨⟨hn,hm⟩,ha⟩,hb⟩ :
      ((identifier c.name = true ∧ identifier c.method = true) ∧ c.first.lex = true) ∧
        c.second.lex = true := by simpa [names] using h
  have aa := arg_no_lf632 c.first ha
  have bb := arg_no_lf632 c.second hb
  simp only [Call2.emit,String.append_assoc]
  exact ⟨nonempty_prefix632 _ _ (by decide),by avoidChar623⟩

private theorem where_line_clean632 (w : Where2)
    (h : (identifier w.role && w.args.all Pat.lex &&
      w.named.elim true (fun (n,r) => identifier n && rhsLex r)) = true) :
    w.emit.toList ≠ [] ∧ '\n' ∉ w.emit.toList := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨roleLex,argsLex⟩,namedLex⟩ := h
  have ins : ∀ s ∈ w.args.map Pat.emit,'\n' ∉ s.toList := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact pat_no_lf632 p (List.all_eq_true.mp argsLex p hp)
  have outs : ∀ s ∈ w.named.toList.map (fun (n,x) => n ++ " = " ++ x.emit),'\n' ∉ s.toList := by
    intro s hs
    obtain ⟨⟨n,x⟩,hx,rfl⟩ := List.mem_map.mp hs
    have hx' : w.named = some (n,x) := by simpa using hx
    have ⟨hn,hr⟩ : identifier n = true ∧ rhsLex x = true := by simpa [hx'] using namedLex
    have rd : x.names = true := by cases x <;> exact hr
    avoidChar623
  have all := no_lf_intercalate632 ", " (by decide) _
    (by intro s hs; exact (List.mem_append.mp hs).elim (ins s) (outs s))
  constructor
  · simp only [Where2.emit,String.append_assoc]
    exact nonempty_prefix632 _ _ (by decide)
  · simp only [Where2.emit]
    avoidChar623

private theorem multi_body_clean632 (v : String × Body) (h : bodyFieldLex v = true) :
    (multiBodyLine v).toList ≠ [] ∧ '\n' ∉ (multiBodyLine v).toList := by
  cases v with
  | mk n b =>
    have ⟨hn,hb⟩ : identifier n = true ∧ bodyLex b = true := by simpa [bodyFieldLex] using h
    have lf := body_no_lf632 b hb
    simp only [multiBodyLine,String.append_assoc]
    exact ⟨nonempty_prefix632 _ _ (by decide),by avoidChar623⟩

theorem clean_binary_role_lines632 (r : Role2) (arity : r.arity = 2)
    (h : declLex (.role r.declaration) = true) :
    CleanLines623 (r.header :: roleBodyLines632 r) := by
  have ⟨⟨nms,ht⟩,hb⟩ :
      (names [r.declaration.name,r.declaration.method,r.declaration.returns] = true ∧
        r.declaration.types.all (fun t => identifier t.1 && t.2.elim true identifier) = true) ∧
        r.declaration.defaultBody.elim true bodyFieldLex = true := by
    simpa [declLex] using h
  have ⟨hn,hm,hr⟩ : identifier r.declaration.name = true ∧
      identifier r.declaration.method = true ∧ identifier r.declaration.returns = true := by
    simpa [names,and_assoc] using nms
  intro s seen
  simp only [roleBodyLines632,arity,ite_true,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | (types | rfl) | body
  · simp only [Role2.header,arity,ite_true,String.append_assoc]
    exact ⟨nonempty_prefix632 _ _ (by decide),by avoidChar623⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp types
    exact type_line_clean632 p (List.all_eq_true.mp ht p hp)
  · simp only [Role2.signature,arity,ite_true,String.append_assoc]
    exact ⟨nonempty_prefix632 _ _ (by decide),by avoidChar623⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp body
    have q : r.declaration.defaultBody = some v := by simpa using hv
    exact multi_body_clean632 v (by simpa [q] using hb)

theorem clean_impl_lines632 (d : Impl2) (h : (Row2.impl d).lex = true) :
    CleanLines623 (d.header :: implBodyLines632 d) := by
  simp only [Row2.lex,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hn,hp⟩,hw⟩,ho⟩,hb⟩ := h
  intro s seen
  simp only [implBodyLines632,List.mem_cons,List.mem_append] at seen
  rcases seen with rfl | ((whereObs | outObs) | bodyObs)
  · have non := no_lf_intercalate632 " " (by decide) (d.heads.map Pat.emit) (by
      intro s hs
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hs
      exact pat_no_lf632 p (List.all_eq_true.mp hp p hp'))
    simp only [Impl2.header,String.append_assoc]
    refine ⟨nonempty_prefix632 _ _ (by decide),?_⟩
    split <;> avoidChar623
  · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp whereObs
    exact where_line_clean632 p (List.all_eq_true.mp hw p hp')
  · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp outObs
    exact out_line_clean632 p (List.all_eq_true.mp ho p hp')
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp bodyObs
    have q : d.body = some v := by simpa using hv
    exact multi_body_clean632 v (by simpa [q] using hb)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
