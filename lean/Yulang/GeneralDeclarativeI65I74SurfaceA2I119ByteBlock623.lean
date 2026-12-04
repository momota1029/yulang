import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteClean623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

private theorem parse_enum_block623 (n t : String)
    (hn : identifier n = true) (ht : identifier t = true) :
    parseBlock (Row.emit (.enum n t)) = some [.enum n t] := by
  let s := n ++ " = " ++ t
  have frame : Row.emit (.enum n t) = "enum " ++ s := by
    simp [s,Row.emit,String.append_assoc]
  have lexical : Row.lexical (.enum n t) = true := by simp [Row.lexical,names,hn,ht]
  have inside : (Row.enum n t).emit ∈ declLines623 (.enum n t) := by simp [declLines623]
  have lf := (declaration_lines_clean623 _ lexical _ inside).2
  have lines := splitAll_clean_token623 '\n' [] (Row.emit (.enum n t)) "\n" rfl lf
  have r : (Row.emit (.enum n t)).startsWith "role " = false := by
    rw [frame]
    exact starts_after_fixed_prefix623 "enum " "role " s (by decide) (by rw [starts_reflect]; decide)
  have i : (Row.emit (.enum n t)).startsWith "impl " = false := by
    rw [frame]
    exact starts_after_fixed_prefix623 "enum " "impl " s (by decide) (by rw [starts_reflect]; decide)
  have e : (Row.emit (.enum n t)).startsWith "enum " = true := by rw [frame,starts_append623]
  have u : unframe (Row.emit (.enum n t)) "enum " "" = some s := by
    rw [frame]; exact unframe_only_prefix623 _ _
  have sp : split2 s " = " = some (n,t) :=
    split2_clean_tokens623 ' ' ['=',' '] n t " = " rfl (by avoidChar623) (by avoidChar623)
  unfold parseBlock
  rw [lines]
  simp [r,i,e,u,sp,ident,hn,ht]

theorem parse_declaration_block623 (r : Row)
    (hc : sourceDecl r = true) (hl : r.lexical = true) :
    parseBlock r.emit = some [r] := by
  cases r with
  | call c => contradiction
  | enum n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by
      simpa [Row.lexical,names] using hl
    exact parse_enum_block623 n t hn ht
  | role r =>
    have non : declLines623 (.role r) ≠ [] := by simp [declLines623,roleLines623]
    have ls := split_lf_lines623 _ non (declaration_lines_clean623 _ hl)
    rw [row_spell_via_lines623]
    unfold parseBlock
    rw [ls]
    have shape : declLines623 (.role r) =
        ("role " ++ r.name ++ " 'x:") :: (roleLines623 r).tail := by
      simp [declLines623,roleLines623]
    have yes : ("role " ++ r.name ++ " 'x:").startsWith "role " = true := by
      simpa only [← String.append_assoc] using starts_append623 "role " (r.name ++ " 'x:")
    rw [shape]
    simp [yes,parse_role_lines623 r hl]
  | impl d =>
    have non : declLines623 (.impl d) ≠ [] := by simp [declLines623,implLines623]
    have ls := split_lf_lines623 _ non (declaration_lines_clean623 _ hl)
    rw [row_spell_via_lines623]
    unfold parseBlock
    rw [ls]
    have shape : declLines623 (.impl d) =
        ("impl " ++ d.role ++ " " ++ d.head.emit ++ ":") :: (implLines623 d).tail := by
      simp [declLines623,implLines623,List.append_assoc]
    have yes : ("impl " ++ d.role ++ " " ++ d.head.emit ++ ":").startsWith "impl " = true := by
      simp only [String.append_assoc]
      apply starts_append623
    have no : ("impl " ++ d.role ++ " " ++ d.head.emit ++ ":").startsWith "role " = false := by
      simp only [String.append_assoc]
      exact starts_after_fixed_prefix623 "impl " "role " _ (by decide) (by rw [starts_reflect]; decide)
    rw [shape]
    simp [yes,no,parse_impl_lines623 d hl]

private theorem prefix_mismatch623 (s prefixText : String) (p q : Char) (ps qs : List Char)
    (hp : s.toList = p::ps) (hq : prefixText.toList = q::qs) (hn : p ≠ q) :
    s.startsWith prefixText = false := by
  rw [starts_reflect]
  simp [charStarts,hp,hq,hn]

theorem parse_final_calls_block623 (a b : Call) (ha : Row.lexical (.call a) = true)
    (hb : Row.lexical (.call b) = true) :
    parseBlock (String.intercalate "\n" [a.emit,b.emit]) = some [.call a,.call b] := by
  have clean : CleanLines623 [a.emit,b.emit] := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact call_clean_line623 a ha
    · exact call_clean_line623 b hb
  have sp := split_lf_lines623 _ (by simp) clean
  have form : ∃ tail, a.emit.toList = 'm' :: tail := by
    refine ⟨'y' :: ' ' :: (a.binding ++ " = " ++ a.receiver.emit ++ "." ++ a.method ++ " ()").toList, ?_⟩
    simp only [Call.emit,String.toList_append,List.append_assoc]
    rfl
  obtain ⟨tail,hm⟩ := form
  have rn := prefix_mismatch623 a.emit "role " 'm' 'r' tail _ hm rfl (by decide)
  have im := prefix_mismatch623 a.emit "impl " 'm' 'i' tail _ hm rfl (by decide)
  have my : a.emit.startsWith "my " = true := by
    simp only [Call.emit,String.append_assoc]
    apply starts_append623
  unfold parseBlock
  rw [sp]
  simp [rn,im,my,List.mapM_cons,call_emit_roundtrip623 a ha,call_emit_roundtrip623 b hb]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
