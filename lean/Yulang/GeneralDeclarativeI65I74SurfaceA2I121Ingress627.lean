import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Source627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119CanonicalDecode623

set_option maxHeartbeats 3000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

private theorem divide_avoids_delimiter627 (mark : Char) (sep xs rev : List Char) (n : Nat)
    (has : mark ∈ sep) (absent : mark ∉ xs) :
    divide n sep xs rev = [rev.reverse ++ xs] := by
  induction n generalizing xs rev with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [divide]
    | cons x xs =>
      have nope : ((x::xs).take sep.length == sep) = false := by
        rw [beq_eq_false_iff_ne]
        intro eq
        exact absent (List.mem_of_mem_take (eq.symm ▸ has))
      have tl : mark ∉ xs := fun m => absent (List.mem_cons_of_mem _ m)
      simp only [divide,nope,Bool.false_eq_true,ite_false,ih xs (x::rev) tl]
      simp [List.reverse_cons,List.append_assoc]

private theorem no_delimiter627 (m : Char) (s sep : String)
    (has : m ∈ sep.toList) (absent : m ∉ s.toList) : splitAll s sep = [s] := by
  unfold splitAll
  dsimp only
  rw [divide_avoids_delimiter627 m _ _ _ _ has absent]
  simp

theorem rec_emit_is_parsed (a : Rec) (h : a.lexical = true) :
    parseRec a.emit = some a := by
  rcases a with ⟨n,p,t,f,c,x⟩
  have ⟨hn,hp,ht,hf,hc,hx⟩ :
      identifier n = true ∧ identifier p = true ∧ identifier t = true ∧
      identifier f = true ∧ identifier c = true ∧ identifier x = true := by
    simpa [Rec.lexical,names,and_assoc] using h
  let ann := p ++ ": " ++ t
  let header := n ++ "(" ++ ann
  let app := c ++ " " ++ x
  let rhs := f ++ ": " ++ app
  let core := header ++ ") = {" ++ rhs
  have render : (Rec.mk n p t f c x).emit = "my " ++ core ++ "}" := by
    simp [Rec.emit,Rec.prefix,core,header,ann,rhs,app,String.append_assoc]
  have hsplit := split2_clean_tokens623 ')' [' ','=',' ','{'] header rhs ") = {" rfl
    (by dsimp [header,ann]; avoidChar623) (by dsimp [rhs,app]; avoidChar623)
  have hname := split2_clean_tokens623 '(' [] n ann "(" rfl
    (by avoidChar623) (by dsimp [ann]; avoidChar623)
  have hann := split2_clean_tokens623 ':' [' '] p t ": " rfl (by avoidChar623) (by avoidChar623)
  have hfield := split2_clean_tokens623 ':' [' '] f app ": " rfl
    (by avoidChar623) (by dsimp [app]; avoidChar623)
  have happ := split2_clean_tokens623 ' ' [] c x " " rfl (by avoidChar623) (by avoidChar623)
  rw [render]
  simp [parseRec,unframe_append623,show split2 core ") = {" = some (header,rhs) from hsplit,
    show split2 header "(" = some (n,ann) from hname,show split2 ann ": " = some (p,t) from hann,
    show split2 rhs ": " = some (f,app) from hfield,show split2 app " " = some (c,x) from happ,ident,hn,hp,ht,hf,hc,hx]

theorem demand_emit_is_parsed (a : DemandCall) (h : a.lexical = true) :
    parseDemandCall a.emit = some a := by
  rcases a with ⟨b,f,x,m⟩
  have ⟨hb,hf,hx,hm⟩ : identifier b = true ∧ identifier f = true ∧
      identifier x = true ∧ identifier m = true := by
    simpa [DemandCall.lexical,names,and_assoc] using h
  let app := f ++ " " ++ x
  let rhs := app ++ "]." ++ m
  let core := b ++ " = [" ++ rhs
  have render : (DemandCall.mk b f x m).emit = "my " ++ core ++ " ()" := by
    simp [DemandCall.emit,DemandCall.prefix,core,rhs,app,String.append_assoc]
  have eq : '=' ∉ rhs.toList := by dsimp [rhs,app]; avoidChar623
  have outer : split2 core " = [" = some (b,rhs) := by
    unfold core split2
    rw [splitAll_after_clean_token623 ' ' ['=',' ','['] b rhs " = [" rfl (by avoidChar623),
      no_delimiter627 '=' rhs " = [" (by decide) eq]
  have inner := split2_clean_tokens623 ']' ['.'] app m "]." rfl
    (by dsimp [app]; avoidChar623) (by avoidChar623)
  have ap := split2_clean_tokens623 ' ' [] f x " " rfl (by avoidChar623) (by avoidChar623)
  rw [render]
  simp [parseDemandCall,unframe_append623,outer,show split2 rhs "]." = some (app,m) from inner,
    show split2 app " " = some (f,x) from ap,ident,hb,hf,hx,hm]

private theorem rec_line627 (a : Rec) (h : a.lexical = true) :
    a.emit.toList ≠ [] ∧ '\n' ∉ a.emit.toList := by
  rcases a with ⟨n,p,t,f,c,x⟩
  have ⟨hn,hp,ht,hf,hc,hx⟩ :
      identifier n = true ∧ identifier p = true ∧ identifier t = true ∧
      identifier f = true ∧ identifier c = true ∧ identifier x = true := by
    simpa [Rec.lexical,names,and_assoc] using h
  constructor
  · simp [Rec.emit,Rec.prefix,String.toList_append]
  · unfold Rec.emit Rec.prefix
    dsimp only
    avoidChar623

private theorem demand_line627 (a : DemandCall) (h : a.lexical = true) :
    a.emit.toList ≠ [] ∧ '\n' ∉ a.emit.toList := by
  rcases a with ⟨b,f,x,m⟩
  have ⟨hb,hf,hx,hm⟩ : identifier b = true ∧ identifier f = true ∧
      identifier x = true ∧ identifier m = true := by
    simpa [DemandCall.lexical,names,and_assoc] using h
  constructor
  · simp [DemandCall.emit,DemandCall.prefix,String.toList_append]
  · unfold DemandCall.emit DemandCall.prefix
    dsimp only
    avoidChar623

private theorem declared_blocks_parse627 (ds : File)
    (legal : ds.all sourceDecl = true) (lex : ds.all Row.lexical = true) :
    (ds.map Row.emit).mapM parseDecl = some ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    have ⟨leg,rest⟩ : sourceDecl x = true ∧ xs.all sourceDecl = true := by simpa using legal
    have ⟨hd,tl⟩ : x.lexical = true ∧ xs.all Row.lexical = true := by simpa using lex
    have row : parseDecl x.emit = some x := by
      simp [parseDecl,parse_declaration_block623 x leg hd,leg]
    simp [List.mapM_cons,row,ih rest tl]

theorem canonical_document_bytes_are_actually_decoded {bytes : ByteArray} {q : Nat}
    {f : Document} (h : Canonical bytes q f) : decodeDocument bytes = some f := by
  obtain ⟨bs,_,decl,lex,rec,pr,co⟩ := h
  let callLines := [f.producer.emit,f.consumer.emit]
  let calls := String.intercalate "\n" callLines
  let blocks := f.decls.map Row.emit ++ [f.recursion.emit,calls]
  have render : f.emit = String.intercalate "\n\n" blocks ++ "\n" := by
    simp [Document.emit,blocks,calls,callLines,String.intercalate_cons_cons]
  have recClean := rec_line627 f.recursion rec
  have pClean := call_clean_line623 f.producer pr
  have cClean := demand_line627 f.consumer co
  have callClean : CleanLines623 callLines := by
    intro line mem
    simp only [callLines,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact pClean
    · exact cClean
  have clean : ∀ s ∈ blocks, CleanBlock622 s.toList := by
    intro s mem
    simp only [blocks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with row | rr | cc
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp row
      rw [row_spell_via_lines623]
      exact cleanBlock_of_lines623 _ (declaration_lines_clean623 r (List.all_eq_true.mp lex r hr))
    · subst s
      have hh : CleanLines623 [f.recursion.emit] := by
        intro s mem
        rw [List.mem_singleton] at mem
        subst s
        exact recClean
      simpa using cleanBlock_of_lines623 _ hh
    · subst s
      exact cleanBlock_of_lines623 _ callClean
  have utf : String.fromUTF8? bytes = some f.emit := by
    rw [bs]
    exact S1.string_from_its_own_bytes _
  have frame : unframe f.emit "" "\n" = some (String.intercalate "\n\n" blocks) := by
    rw [render]
    exact trailing_lf_frames622 _
  have blocksRead := split_all_good_blocks622 blocks (by simp [blocks]) clean
  have rows := declared_blocks_parse627 f.decls decl lex
  have lines := split_lf_lines623 callLines (by simp [callLines]) callClean
  have lines' : splitAll calls "\n" = [f.producer.emit,f.consumer.emit] := lines
  have reversed : blocks.reverse = calls :: f.recursion.emit :: (f.decls.map Row.emit).reverse := by
    simp [blocks]
  unfold decodeDocument
  simp only [utf,Option.bind_eq_bind,Option.bind_some,frame,blocksRead,reversed,List.reverse_reverse,
    rows,lines',rec_emit_is_parsed f.recursion rec,call_emit_roundtrip623 f.producer pr,
    demand_emit_is_parsed f.consumer co]
  cases f
  simp

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
