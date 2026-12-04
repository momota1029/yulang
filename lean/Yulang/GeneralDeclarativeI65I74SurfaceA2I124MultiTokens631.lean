import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
set_option linter.unusedSimpArgs false

theorem parseCallNames_written (c n : String) (hc : identifier c = true) (hn : identifier n = true) :
    parseCallNames (c ++ " " ++ n) = some (c,n) := by
  have tok := split2_clean_tokens623 ' ' [] c n " " rfl (by avoidChar623) (by avoidChar623)
  simp [parseCallNames,tok,ident,hc,hn]

/-- Each actual argument spelling round-trips independently. It is its
own written term, not a token pattern on the selected candidate. -/
theorem parseArg_written {a : WrittenArg} (h : a.lex = true) :
    parseArg a.emit = some a := by
  cases a with
  | atom n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by simpa [WrittenArg.lex,names] using h
    let s := n ++ "::" ++ t
    have l : s.startsWith "[" = false := I122.starts_no_mark s "[" '[' (by decide) (by
      dsimp [s]; avoidChar623)
    have r : s.startsWith "{" = false := I122.starts_no_mark s "{" '{' (by decide) (by
      dsimp [s]; avoidChar623)
    have col : s.contains ':' = true := by simp [s,String.contains_char_eq,String.toList_append]
    have tok := split2_clean_tokens623 ':' [':'] n t "::" rfl (by avoidChar623) (by avoidChar623)
    change parseArg s = _
    simp [parseArg,l,r,col,s,tok,ident,hn,ht]
  | direct c n =>
    have ⟨hc,hn⟩ : identifier c = true ∧ identifier n = true := by simpa [WrittenArg.lex,names] using h
    let s := c ++ " " ++ n
    have l : s.startsWith "[" = false := I122.starts_no_mark s "[" '[' (by decide) (by
      dsimp [s]; avoidChar623)
    have r : s.startsWith "{" = false := I122.starts_no_mark s "{" '{' (by decide) (by
      dsimp [s]; avoidChar623)
    have col : s.contains ':' = false := by
      have absent : ':' ∉ s.toList := by dsimp [s]; avoidChar623
      simp [String.contains_char_eq,absent]
    change parseArg s = _
    simp [parseArg,l,r,col,s,parseCallNames_written c n hc hn]
  | listed c n =>
    have ⟨hc,hn⟩ : identifier c = true ∧ identifier n = true := by simpa [WrittenArg.lex,names] using h
    let s := c ++ " " ++ n
    change parseArg ("[" ++ s ++ "]") = _
    have l : ("[" ++ s ++ "]").startsWith "[" = true := by
      rw [String.append_assoc]; exact starts_append623 _ _
    simp [parseArg,l,unframe_append623,s,parseCallNames_written c n hc hn]
  | record f c n =>
    have ⟨hf,hc,hn⟩ : identifier f = true ∧ identifier c = true ∧ identifier n = true := by
      simpa [WrittenArg.lex,names,and_assoc] using h
    let s := f ++ ": " ++ (c ++ " " ++ n)
    have l : ("{" ++ s ++ "}").startsWith "[" = false := I122.starts_no_mark _ "[" '[' (by decide) (by
      dsimp [s]; avoidChar623)
    have r : ("{" ++ s ++ "}").startsWith "{" = true := by
      rw [String.append_assoc]; exact starts_append623 _ _
    have tok := split2_clean_tokens623 ':' [' '] f (c ++ " " ++ n) ": " rfl (by avoidChar623) (by
      avoidChar623)
    rw [show (WrittenArg.record f c n).emit = "{" ++ s ++ "}" by simp [WrittenArg.emit,s,String.append_assoc]]
    simp [parseArg,l,r,unframe_append623,s,tok,parseCallNames_written c n hc hn,ident,hf]

/-- The original term grammar contains no close-parenthesis marker inside
an argument, so the receiver delimiter is independent of the second term. -/
theorem argument_no_close {a : WrittenArg} (h : a.lex = true) : ')' ∉ a.emit.toList := by
  cases a with
  | atom n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by simpa [WrittenArg.lex,names] using h
    simp only [WrittenArg.emit]
    avoidChar623
  | direct c n =>
    have ⟨hc,hn⟩ : identifier c = true ∧ identifier n = true := by simpa [WrittenArg.lex,names] using h
    simp only [WrittenArg.emit]
    avoidChar623
  | listed c n =>
    have ⟨hc,hn⟩ : identifier c = true ∧ identifier n = true := by simpa [WrittenArg.lex,names] using h
    simp only [WrittenArg.emit]
    avoidChar623
  | record f c n =>
    have ⟨hf,hc,hn⟩ : identifier f = true ∧ identifier c = true ∧ identifier n = true := by
      simpa [WrittenArg.lex,names,and_assoc] using h
    simp only [WrittenArg.emit]
    avoidChar623

/-- Round-trip the complete written call, preserving which token appears
at each ordinary argument position. -/
theorem parseCall2_written (c : Call2) (hn : identifier c.name = true)
    (hm : identifier c.method = true) (ha : c.first.lex = true) (hb : c.second.lex = true) :
    parseCall2 c.emit = some c := by
  have aa := parseArg_written ha
  have bb := parseArg_written hb
  let s₂ := c.method ++ " (" ++ c.second.emit
  let s₁ := c.first.emit ++ ")." ++ s₂
  let body := c.name ++ " = (" ++ s₁
  have e : c.emit = "my " ++ body ++ ")" := by simp [Call2.emit,body,s₁,s₂,String.append_assoc]
  have first := splitFirst_after_clean_token623 ' ' ['=',' ','('] c.name s₁ " = (" rfl (by avoidChar623)
  have second := splitFirst_after_clean_token623 ')' ['.'] c.first.emit s₂ ")." rfl (argument_no_close ha)
  have third := splitFirst_after_clean_token623 ' ' ['('] c.method c.second.emit " (" rfl (by avoidChar623)
  cases c
  simp [parseCall2,e,unframe_append623,body,s₁,s₂,first,second,third,aa,bb,ident,hn,hm]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
