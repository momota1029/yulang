import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteImpl623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def CleanLines623 (ss : List String) : Prop :=
    ∀ s ∈ ss, s.toList ≠ [] ∧ '\n' ∉ s.toList

theorem split_lf_lines623 (ss : List String) (noEmpty : ss ≠ [])
    (h : CleanLines623 ss) :
    splitAll (String.intercalate "\n" ss) "\n" = ss := by
  induction ss with
  | nil => contradiction
  | cons a ss ih =>
    cases ss with
    | nil =>
      rw [String.intercalate_singleton]
      exact splitAll_clean_token623 '\n' [] a "\n" rfl (h a (by simp)).2
    | cons b bs =>
      rw [String.intercalate_cons_cons,splitAll_after_clean_token623 '\n' [] a _ "\n" rfl (h a (by simp)).2]
      rw [ih (by simp) (fun x hx => h x (by simp [hx]))]

private theorem cleanBlock_prepend_safe623 (xs tail : List Char)
    (hn : '\n' ∉ xs) (ht : CleanBlock622 tail) :
    CleanBlock622 (xs ++ tail) := by
  induction xs with
  | nil => exact ht
  | cons a as ih =>
    have ha : a ≠ '\n' := fun e => hn (by simp [e])
    have next : CleanBlock622 (as ++ tail) := ih (fun hm => hn (List.mem_cons_of_mem _ hm))
    simp only [List.cons_append]
    cases h : as ++ tail with
    | nil => exact ha
    | cons k ks => exact ⟨Or.inl ha,h ▸ next⟩

private theorem no_lf_after_one_lf623 (b : String) (bs : List String)
    (h : CleanLines623 (b::bs)) (tail : CleanBlock622 (String.intercalate "\n" (b::bs)).toList) :
    CleanBlock622 ('\n' :: (String.intercalate "\n" (b::bs)).toList) := by
  have ⟨ne,no⟩ := h b (by simp)
  have orig : ∃ xs, (String.intercalate "\n" (b::bs)).toList = b.toList ++ xs := by
    cases bs with
    | nil => exact ⟨[],by simp⟩
    | cons c cs =>
      rw [String.intercalate_cons_cons]
      simp only [String.toList_append,List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨xs,hh⟩ := orig
  cases hb : b.toList with
  | nil => exact (ne hb).elim
  | cons x ys =>
    rw [hh,hb,List.cons_append] at tail ⊢
    exact ⟨Or.inr (fun e => no (by simp [hb,e])),tail⟩

theorem cleanBlock_of_lines623 (ss : List String) (h : CleanLines623 ss) :
    CleanBlock622 (String.intercalate "\n" ss).toList := by
  induction ss with
  | nil => trivial
  | cons a ss ih =>
    have no := (h a (by simp)).2
    cases ss with
    | nil =>
      rw [String.intercalate_singleton]
      simpa using cleanBlock_prepend_safe623 a.toList [] no trivial
    | cons b bs =>
      have hh : CleanLines623 (b::bs) := fun x hx => h x (by simp [hx])
      have rest := no_lf_after_one_lf623 b bs hh (ih hh)
      rw [String.intercalate_cons_cons]
      simp only [String.toList_append,List.append_assoc]
      exact cleanBlock_prepend_safe623 _ _ no rest

private theorem nonempty_of_prefix623 (pre s : String) (hp : pre.toList ≠ []) :
    (pre ++ s).toList ≠ [] := by
  intro h
  exact hp (List.append_eq_nil_iff.mp (by simpa only [String.toList_append] using h)).1

private theorem body_no_lf623 (b : Body) (h : b.lexical623 = true) :
    '\n' ∉ b.emit.toList := by
  cases b with
  | string s =>
    have f : s.toList.all (fun c => c != '\"' && c != '\\' && c != '\n') = true := h
    have hn : '\n' ∉ s.toList := by
      intro hm
      have bad := (List.all_eq_true.mp f) '\n' hm
      simp at bad
    simp [Body.emit,String.toList_append,hn]
  | ctor n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by
      simpa [Body.lexical623,names] using h
    unfold Body.emit
    avoidChar623

private theorem head_no_lf623 (t : Head)
    (h : (match t with | .named s | .listVar s => identifier s) = true) :
    '\n' ∉ t.emit.toList := by
  cases t with
  | named s => exact identifier_avoids623 h _ (by decide)
  | listVar s =>
    have hs : identifier s = true := h
    unfold Head.emit
    avoidChar623

private theorem clause_clean_line623 (w : Clause) (h : w.lexical = true) :
    w.emit.toList ≠ [] ∧ '\n' ∉ w.emit.toList := by
  have ⟨hb,hr,ho,he⟩ :
      identifier w.binder = true ∧ identifier w.role = true ∧ identifier w.outName = true ∧
        w.expectation.names = true := by simpa [Clause.lexical,names,and_assoc] using h
  constructor
  · unfold Clause.emit
    simp only [String.append_assoc]
    exact nonempty_of_prefix623 _ _ (by decide)
  · unfold Clause.emit
    avoidChar623

theorem call_clean_line623 (c : Call) (h : Row.lexical (.call c) = true) :
    c.emit.toList ≠ [] ∧ '\n' ∉ c.emit.toList := by
  have ⟨hr,hb,hm⟩ : receiverLex623 c.receiver = true ∧ identifier c.binding = true ∧
      identifier c.method = true := by
    change (receiverLex623 c.receiver && names [c.binding,c.method]) = true at h
    simpa [names] using h
  have hh := receiver_emit_avoids623 '\n' c.receiver hr (by decide) (by decide)
  constructor
  · unfold Call.emit
    simp only [String.append_assoc]
    exact nonempty_of_prefix623 _ _ (by decide)
  · unfold Call.emit
    avoidChar623

theorem declaration_lines_clean623 (r : Row) (h : r.lexical = true) :
    CleanLines623 (declLines623 r) := by
  cases r with
  | enum n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by
      simpa [Row.lexical,names] using h
    intro x hx
    simp [declLines623] at hx
    subst x
    constructor
    · simp only [Row.emit,String.append_assoc]
      exact nonempty_of_prefix623 _ _ (by decide)
    · unfold Row.emit
      avoidChar623
  | role r =>
    have hh : names ([r.name,r.method,r.returns] ++ r.assoc.toList) = true := h
    have ⟨hn,hm,hr,ha⟩ :
        identifier r.name = true ∧ identifier r.method = true ∧ identifier r.returns = true ∧
          names r.assoc.toList = true := by simpa [names,Bool.and_eq_true,and_assoc] using hh
    intro x hx
    simp only [declLines623,roleLines623,List.cons_append,List.mem_cons,
      List.mem_append,List.not_mem_nil,or_false,false_or,List.mem_map] at hx
    rcases hx with rfl | ⟨v,hv,rfl⟩ | rfl
    · constructor
      · simp only [String.append_assoc]; exact nonempty_of_prefix623 _ _ (by decide)
      · avoidChar623
    · have hi : identifier v = true := List.all_eq_true.mp ha v hv
      exact ⟨nonempty_of_prefix623 _ _ (by decide),by avoidChar623⟩
    · constructor
      · simp only [String.append_assoc]; exact nonempty_of_prefix623 _ _ (by decide)
      · avoidChar623
  | impl i =>
    have ⟨hn,hm,hh,hb,_,hc,ho⟩ := impl_lexical_fields623 i h
    have hd := head_no_lf623 i.head hh
    have bd := body_no_lf623 i.body hb
    intro x hx
    simp only [declLines623,implLines623,List.cons_append,List.mem_cons,
      List.mem_append,List.not_mem_nil,or_false,false_or,List.mem_map] at hx
    rcases hx with rfl | (⟨c,hc',rfl⟩ | ⟨⟨o,v⟩,hv,rfl⟩) | rfl
    · constructor
      · simp only [String.append_assoc]; exact nonempty_of_prefix623 _ _ (by decide)
      · avoidChar623
    · exact clause_clean_line623 c (List.all_eq_true.mp hc c hc')
    · have e : i.output = some (o,v) := by simpa using hv
      have ⟨hno,hv'⟩ : identifier o = true ∧ v.names = true := by simpa [e] using ho
      constructor
      · simp only [String.append_assoc]; exact nonempty_of_prefix623 _ _ (by decide)
      · avoidChar623
    · constructor
      · simp only [String.append_assoc]; exact nonempty_of_prefix623 _ _ (by decide)
      · avoidChar623
  | call c =>
    intro s hs
    simp [declLines623] at hs
    subst s
    exact call_clean_line623 c h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
