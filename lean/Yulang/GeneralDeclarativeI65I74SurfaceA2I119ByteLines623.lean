import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteAtoms623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

theorem unframe_only_prefix623 (p x : String) : unframe (p ++ x) p "" = some x := by
  simpa using unframe_append623 p x ""

theorem unframe_only_suffix623 (p x : String) : unframe (x ++ p) "" p = some x := by
  simpa using unframe_append623 "" x p

syntax "avoidChar623" : tactic
macro_rules
  | `(tactic| avoidChar623) => `(tactic| (first
    | assumption
    | apply string_append_avoids623 <;> avoidChar623
    | (apply identifier_avoids623 <;> first | assumption | decide)
    | (apply rhs_emit_avoids623 <;> first | assumption | decide)
    | decide))

theorem clause_emit_roundtrip623 (w : Clause) (h : w.lexical = true) :
    parseClause w.emit = some w := by
  rcases w with ⟨b,r,o,e⟩
  have ⟨hb,hr,ho,he⟩ :
      identifier b = true ∧ identifier r = true ∧ identifier o = true ∧ e.names = true := by
    simpa [Clause.lexical,names,and_assoc] using h
  let eq := o ++ " = " ++ e.emit
  let ask := r ++ "(" ++ eq
  let core := b ++ ": " ++ ask
  have frame : (Clause.mk b r o e).emit = "    where '" ++ core ++ ")" := by
    simp [Clause.emit,core,ask,eq,String.append_assoc]
  have ask_no_colon : ':' ∉ ask.toList := by
    dsimp [ask,eq]
    avoidChar623
  have eq_no_paren : '(' ∉ eq.toList := by
    dsimp [eq]
    avoidChar623
  have splitA := split2_clean_tokens623 ':' [' '] b ask ": " rfl (by avoidChar623) ask_no_colon
  have splitB := split2_clean_tokens623 '(' [] r eq "(" rfl (by avoidChar623) eq_no_paren
  have splitC := split2_clean_tokens623 ' ' ['=',' '] o e.emit " = " rfl (by avoidChar623) (by avoidChar623)
  rw [frame]
  simp [parseClause,unframe_append623,show split2 core ": " = some (b,ask) from splitA,
    show split2 ask "(" = some (r,eq) from splitB, show split2 eq " = " = some (o,e.emit) from splitC,
    ident,hb,hr,ho,rhs_emit_roundtrip623 e he]

def Body.lexical623 : Body → Bool
  | .string s => s.toList.all (fun c => c != '\"' && c != '\\' && c != '\n')
  | .ctor a b => names [a,b]

theorem body_emit_roundtrip623 (b : Body) (h : b.lexical623 = true) :
    parseBody b.emit = some b := by
  cases b with
  | string s =>
    have hs : s.toList.all (fun c => c != '\"' && c != '\\' && c != '\n') = true := h
    simp [parseBody,Body.emit,unframe_append623,hs]
  | ctor n t =>
    obtain ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by
      simpa [Body.lexical623,names] using h
    have no : '\"' ∉ (n ++ "::" ++ t).toList := by avoidChar623
    have split := split2_clean_tokens623 ':' [':'] n t "::" rfl (by avoidChar623) (by avoidChar623)
    simp [parseBody,Body.emit,unframe_no_first623 _ "\"" "\"" '\"' [] rfl no,split,ident,hn,ht]

theorem receiver_emit_avoids623 (c : Char) (r : Receiver)
    (hr : receiverLex623 r = true)
    (hc : (c.isAlphanum || c == '_') = false)
    (hpunct : c ≠ '[' ∧ c ≠ ':' ∧ c ≠ ']') :
    c ∉ r.emit.toList := by
  cases r with
  | bound n => exact identifier_avoids623 hr c hc
  | singleton n t =>
    obtain ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by simpa [receiverLex623,names] using hr
    simp [Receiver.emit,String.toList_append,identifier_avoids623 hn c hc,
      identifier_avoids623 ht c hc,hpunct.1,hpunct.2.1,hpunct.2.2]

theorem call_emit_roundtrip623 (c : Call) (h : Row.lexical (.call c) = true) :
    parseCall c.emit = some (.call c) := by
  rcases c with ⟨b,r,m⟩
  have ⟨hr,hb,hm⟩ :
      receiverLex623 r = true ∧ identifier b = true ∧ identifier m = true := by
    change (receiverLex623 r && names [b,m]) = true at h
    simpa [names] using h
  let rhs := r.emit ++ "." ++ m
  let core := b ++ " = " ++ rhs
  have frame : (Call.mk b r m).emit = "my " ++ core ++ " ()" := by
    simp [Call.emit,rhs,core,String.append_assoc]
  have rSpace := receiver_emit_avoids623 ' ' r hr (by decide) (by decide)
  have rDot := receiver_emit_avoids623 '.' r hr (by decide) (by decide)
  have bodySpace : ' ' ∉ rhs.toList := by dsimp [rhs]; avoidChar623
  have split1 := split2_clean_tokens623 ' ' ['=',' '] b rhs " = " rfl (by avoidChar623) bodySpace
  have split2' := split2_clean_tokens623 '.' [] r.emit m "." rfl rDot (by avoidChar623)
  rw [frame]
  simp [parseCall,unframe_append623,show split2 core " = " = some (b,rhs) from split1,
    show split2 rhs "." = some (r.emit,m) from split2',
    receiver_emit_roundtrip623 r hr,ident,hb,hm]

theorem role_method_line_roundtrip623 {m ret : String} (hm : identifier m = true)
    (hr : identifier ret = true) :
    (do let line ← unframe ("    our x." ++ m ++ ": () -> " ++ ret) "    our x." ""
        let (a,b) ← split2 line ": () -> "
        return ((← ident a),(← ident b))) = some (m,ret) := by
  have f : "    our x." ++ m ++ ": () -> " ++ ret = "    our x." ++ (m ++ ": () -> " ++ ret) := by
    simp [String.append_assoc]
  have sp := split2_clean_tokens623 ':' [' ','(',')',' ','-','>',' '] m ret ": () -> " rfl
    (by avoidChar623) (by avoidChar623)
  rw [f]
  simp [unframe_only_prefix623,sp,ident,hm,hr]

theorem output_line_roundtrip623 {n : String} {r : Rhs} (hn : identifier n = true)
    (hr : r.names = true) :
    (do let line ← unframe ("    type " ++ n ++ " = " ++ r.emit) "    type " ""
        let (a,b) ← split2 line " = "
        return ((← ident a),(← parseRhs b))) = some (n,r) := by
  have f : "    type " ++ n ++ " = " ++ r.emit = "    type " ++ (n ++ " = " ++ r.emit) := by
    simp [String.append_assoc]
  have sp := split2_clean_tokens623 ' ' ['=',' '] n r.emit " = " rfl (by avoidChar623) (by avoidChar623)
  rw [f]
  simp [unframe_only_prefix623,sp,ident,hn,rhs_emit_roundtrip623 r hr]

theorem impl_method_line_roundtrip623 {m : String} {b : Body} (hm : identifier m = true)
    (hb : b.lexical623 = true) :
    (do let line ← unframe ("    our x." ++ m ++ " u = " ++ b.emit) "    our x." ""
        let (a,v) ← splitFirst line " u = "
        return ((← ident a),(← parseBody v))) = some (m,b) := by
  have f : "    our x." ++ m ++ " u = " ++ b.emit = "    our x." ++ (m ++ " u = " ++ b.emit) := by
    simp [String.append_assoc]
  have sp := splitFirst_after_clean_token623 ' ' ['u',' ','=',' '] m b.emit " u = " rfl (by avoidChar623)
  rw [f]
  simp [unframe_only_prefix623,sp,ident,hm,body_emit_roundtrip623 b hb]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
