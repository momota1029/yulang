import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Source628
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteClean623

set_option maxHeartbeats 3000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

theorem starts_no_mark (s st : String) (m : Char) (inStart : m ∈ st.toList)
    (absent : m ∉ s.toList) : s.startsWith st = false := by
  cases h : s.startsWith st with
  | false => rfl
  | true =>
    obtain ⟨a,aa⟩ := String.startsWith_string_iff.mp h
    have mem : m ∈ s.toList := by rw [←aa]; exact List.mem_append_left _ inStart
    contradiction

private theorem divide_no_match (m : Char) (del xs rev : List Char) (n : Nat)
    (inDel : m ∈ del) (absent : m ∉ xs) :
    divide n del xs rev = [rev.reverse ++ xs] := by
  induction n generalizing xs rev with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [divide]
    | cons x xs =>
      have noMatch : ((x::xs).take del.length == del) = false := by
        rw [beq_eq_false_iff_ne]
        intro eq
        exact absent (List.mem_of_mem_take (eq.symm ▸ inDel))
      have tl : m ∉ xs := fun h => absent (List.mem_cons_of_mem _ h)
      simp only [divide,noMatch,Bool.false_eq_true,ite_false,ih xs (x::rev) tl]
      simp [List.reverse_cons,List.append_assoc]

theorem split_no_mark (s st : String) (m : Char) (inStart : m ∈ st.toList)
    (absent : m ∉ s.toList) : splitAll s st = [s] := by
  unfold splitAll
  dsimp only
  rw [divide_no_match m _ _ _ _ inStart absent]
  simp

theorem ty_no_lf (x : TyRhs) (h : x.lexical = true) : '\n' ∉ x.emit.toList := by
  cases x with
  | named n => exact identifier_avoids623 h _ (by decide)
  | listProj a m =>
    have ⟨ha,hm⟩ : identifier a = true ∧ identifier m = true := by simpa [TyRhs.lexical,names] using h
    unfold TyRhs.emit
    avoidChar623

theorem ty_no_eq (x : TyRhs) (h : x.lexical = true) : '=' ∉ x.emit.toList := by
  cases x with
  | named n => exact identifier_avoids623 h _ (by decide)
  | listProj a m =>
    have ⟨ha,hm⟩ : identifier a = true ∧ identifier m = true := by simpa [TyRhs.lexical,names] using h
    unfold TyRhs.emit
    avoidChar623

theorem parse_ty_emit (x : TyRhs) (h : x.lexical = true) : parseTy x.emit = some x := by
  cases x with
  | named n =>
    have named : identifier n = true := h
    have no := starts_no_mark n "list '" ' ' (by decide) (identifier_avoids623 named _ (by decide))
    simp [parseTy,TyRhs.emit,no,ident,named]
  | listProj a m =>
    have ⟨ha,hm⟩ : identifier a = true ∧ identifier m = true := by simpa [TyRhs.lexical,names] using h
    have emit : (TyRhs.listProj a m).emit = "list '" ++ (a ++ "::" ++ m) := by simp [TyRhs.emit,String.append_assoc]
    rw [emit]
    have pair := split2_clean_tokens623 ':' [':'] a m "::" rfl (by avoidChar623) (by avoidChar623)
    simp [parseTy,starts_append623,unframe_only_prefix623,pair,ident,ha,hm]

theorem body_no_lf (x : MethodBody) (h : x.lexical = true) : '\n' ∉ x.emit.toList := by
  cases x with
  | literal s =>
    have hh : s.toList.all (fun c => c != '"' && c != '\\' && c != '\n') = true := h
    have no : '\n' ∉ s.toList := by
      intro b
      have a := List.all_eq_true.mp hh '\n' b
      simp at a
    simp [MethodBody.emit,Body.emit,String.toList_append,no]
  | listCtor a t =>
    have ⟨ha,ht⟩ : identifier a = true ∧ identifier t = true := by simpa [MethodBody.lexical,names] using h
    unfold MethodBody.emit
    avoidChar623

theorem parse_body_emit (x : MethodBody) (h : x.lexical = true) :
    parseMethodBody x.emit = some x := by
  cases x with
  | literal s =>
    have emit : (MethodBody.literal s).emit = "\"" ++ (s ++ "\"") := by
      simp [MethodBody.emit,Body.emit,String.append_assoc]
    have no : (MethodBody.literal s).emit.startsWith "[" = false := by
      rw [emit]
      exact starts_after_fixed_prefix623 "\"" "[" _ (by decide) (by rw [starts_reflect]; decide)
    have old : parseBody (MethodBody.literal s).emit = some (.string s) :=
      body_emit_roundtrip623 (.string s) h
    unfold parseMethodBody
    rw [no]
    simp [old]
  | listCtor a t =>
    have ⟨ha,ht⟩ : identifier a = true ∧ identifier t = true := by simpa [MethodBody.lexical,names] using h
    have emit : (MethodBody.listCtor a t).emit = "[" ++ (a ++ "::" ++ t) ++ "]" := by
      simp [MethodBody.emit,String.append_assoc]
    have pair := split2_clean_tokens623 ':' [':'] a t "::" rfl (by avoidChar623) (by avoidChar623)
    simp [parseMethodBody,emit,unframe_append623,pair,ident,ha,ht]

theorem parse_method_line (m : String) (b : MethodBody) (hm : identifier m = true)
    (hb : b.lexical = true) : parseMethod (methodLine m b) = some (m,b) := by
  have frame : methodLine m b = "    our x." ++ (m ++ " u = " ++ b.emit) := by
    simp [methodLine,String.append_assoc]
  have pair := splitFirst_after_clean_token623 ' ' ['u',' ','=',' '] m b.emit " u = " rfl (by avoidChar623)
  simp [parseMethod,frame,unframe_only_prefix623,pair,ident,hm,parse_body_emit b hb]

theorem parse_scope_line (a r : String) (ha : identifier a = true) (hr : identifier r = true) :
    parseScope (scopeLine a r) = some (a,r) := by
  have frame : scopeLine a r = "    where '" ++ (a ++ ": " ++ r) := by simp [scopeLine,String.append_assoc]
  have pair := split2_clean_tokens623 ':' [' '] a r ": " rfl (by avoidChar623) (by avoidChar623)
  simp [parseScope,frame,unframe_only_prefix623,pair,ident,ha,hr]

theorem parse_assoc_line (a : String) (x : TyRhs) (ha : identifier a = true)
    (hx : x.lexical = true) : parseAssoc (assocLine a x) = some (a,x) := by
  have frame : assocLine a x = "    type " ++ (a ++ " = " ++ x.emit) := by
    simp [assocLine,assocPrefix,String.append_assoc]
  have pair : split2 (a ++ " = " ++ x.emit) " = " = some (a,x.emit) := by
    unfold split2
    rw [splitAll_after_clean_token623 ' ' ['=',' '] a x.emit " = " rfl (by avoidChar623),
      split_no_mark x.emit " = " '=' (by decide) (ty_no_eq x hx)]
  simp [parseAssoc,frame,unframe_only_prefix623,pair,ident,ha,parse_ty_emit x hx]

theorem parse_role_assoc_line (a : String) (v : Option String) (ha : identifier a = true)
    (hv : v.elim true identifier = true) :
    parseRoleAssoc (match v with
      | none => "    type " ++ a
      | some t => assocLine a (.named t)) = some (a,v) := by
  cases v with
  | none =>
    have one := split_no_mark a " = " ' ' (by decide) (identifier_avoids623 ha _ (by decide))
    simp [parseRoleAssoc,unframe_only_prefix623,one,ident,ha]
  | some t =>
    have ht : identifier t = true := hv
    have frame : assocLine a (.named t) = "    type " ++ (a ++ " = " ++ t) := by
      simp [assocLine,assocPrefix,TyRhs.emit,String.append_assoc]
    have ls := splitAll_after_clean_token623 ' ' ['=',' '] a t " = " rfl (by avoidChar623)
    have last := split_no_mark t " = " ' ' (by decide) (identifier_avoids623 ht _ (by decide))
    simp [parseRoleAssoc,frame,unframe_only_prefix623,ls,last,ident,ha,ht]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
