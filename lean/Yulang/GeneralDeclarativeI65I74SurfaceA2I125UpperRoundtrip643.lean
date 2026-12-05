import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperTokens643
import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperBytes643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem string_utf8_decodes (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  rw [String.toUTF8_eq_toByteArray,String.fromUTF8?,dite_eq_left s.isValidUTF8]
  congr 1

private theorem rev_append (x y : String) : revText (x ++ y) = revText y ++ revText x := by
  apply String.toList_injective
  simp [revText,String.toList_append,List.reverse_append]

private theorem rev_twice (x : String) : revText (revText x) = x := by
  apply String.toList_injective
  simp [revText]

theorem final_line_written (p line : String) (h : '\n' ∉ line.toList) :
    finalLine (p ++ "\n" ++ line ++ "\n") = some (p,line) := by
  have frame : unframe (p ++ "\n" ++ line ++ "\n") "" "\n" =
    some (p ++ "\n" ++ line) := unframe_only_suffix623 _ _
  have h' : '\n' ∉ (revText line).toList := by simpa [revText] using h
  have cut := splitFirst_after_clean_token623 '\n' [] (revText line) (revText p) "\n" rfl h'
  have revForm : revText (p ++ "\n" ++ line) = revText line ++ "\n" ++ revText p := by
    rw [rev_append,rev_append,String.append_assoc]
    rfl
  simp [finalLine,frame,revForm,cut,rev_twice]

theorem closed_call_written (d : UpperDoc)
    (lex : d.Lex) (noParen : ')' ∉ d.form.receiver.toList) :
    readCallLine d.callLine = some (d.binding,d.form.receiver,d.request,d.ordinary) := by
  let s₂ := d.request ++ " (" ++ d.ordinary.emit
  let s₁ := d.form.receiver ++ ")." ++ s₂
  let body := d.binding ++ " = (" ++ s₁
  have frame : d.callLine = "my " ++ body ++ ")" :=
    by simp [UpperDoc.callLine,UpperDoc.callPrefix,UpperDoc.callMiddle,body,s₁,s₂,String.append_assoc]
  have t₁ : splitFirst body " = (" = some (d.binding,s₁) :=
    splitFirst_after_clean_token623 ' ' ['=',' ','('] d.binding s₁ " = (" rfl
      (identifier_avoids623 lex.1 ' ' (by decide))
  have t₂ : splitFirst s₁ ")." = some (d.form.receiver,s₂) :=
    splitFirst_after_clean_token623 ')' ['.'] d.form.receiver s₂ ")." rfl noParen
  have t₃ : splitFirst s₂ " (" = some (d.request,d.ordinary.emit) :=
    splitFirst_after_clean_token623 ' ' ['('] d.request d.ordinary.emit " (" rfl
      (identifier_avoids623 lex.2.1 ' ' (by decide))
  rw [frame]
  simp only [readCallLine,unframe_append623,Option.bind_eq_bind,Option.bind_some,t₁,t₂,t₃,
    ident,lex.1,lex.2.1,ite_true,parseArg_written lex.2.2.1]
  rfl

private theorem argument_no_lf {a : WrittenArg} (h : a.lex = true) : '\n' ∉ a.emit.toList := by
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

private theorem field_clean {f : FieldLit} (l : f.Lex) :
    '\n' ∉ f.emit.toList ∧ ')' ∉ f.emit.toList := by
  unfold FieldLit.emit Body.emit
  have a := identifier_avoids623 l.1 '\n' (by decide)
  have b := identifier_avoids623 l.2.1 '\n' (by decide)
  have c := l.2.2.1.2.2
  have d := identifier_avoids623 l.1 ')' (by decide)
  have e := identifier_avoids623 l.2.1 ')' (by decide)
  have f' : ')' ∉ f.body.toList := l.2.2.2
  simp [String.toList_append,a,b,c,d,e,f']

private theorem nominal_clean {v : NomLit} (l : v.Lex) :
    '\n' ∉ v.emit.toList ∧ ')' ∉ v.emit.toList := by
  have q (a : Char) (ha : (a.isAlphanum || a == '_') = false) (hc : a = '\n' ∨ a = ')') :
      a ∉ v.emit.toList := by
    have h1 := identifier_avoids623 l.1 a ha
    have h2 := identifier_avoids623 l.2.1 a ha
    have h3 := identifier_avoids623 l.2.2.1 a ha
    have h4 := identifier_avoids623 l.2.2.2 a ha
    -- Only used for LF and close parenthesis; the punctuation facts are
    -- supplied in the two concrete cases below.
    rcases hc with rfl | rfl <;> simp [NomLit.emit,String.toList_append,h1,h2,h3,h4]
  exact ⟨q '\n' (by decide) (Or.inl rfl),q ')' (by decide) (Or.inr rfl)⟩

private theorem line_clean (d : UpperDoc) (l : d.Lex) (h : '\n' ∉ d.form.receiver.toList) :
    '\n' ∉ d.callLine.toList := by
  have a := identifier_avoids623 l.1 '\n' (by decide)
  have b := identifier_avoids623 l.2.1 '\n' (by decide)
  have c := argument_no_lf l.2.2.1
  simp [UpperDoc.callLine,UpperDoc.callPrefix,UpperDoc.callMiddle,String.toList_append,a,b,c,h]

private theorem companion_lines_clean (c : CompanionLit) (l : c.Lex) :
    '\n' ∉ c.header.toList ∧ '\n' ∉ (c.methodPrefix ++ c.method ++ c.memberSuffix).toList := by
  have a := identifier_avoids623 l.1 '\n' (by decide)
  have b := identifier_avoids623 l.2.1 '\n' (by decide)
  have d := identifier_avoids623 l.2.2.1 '\n' (by decide)
  have e := identifier_avoids623 l.2.2.2.1 '\n' (by decide)
  have f := identifier_avoids623 l.2.2.2.2.1 '\n' (by decide)
  have g := identifier_avoids623 l.2.2.2.2.2.1 '\n' (by decide)
  have h := l.2.2.2.2.2.2.2.2
  simp [CompanionLit.header,CompanionLit.methodPrefix,CompanionLit.memberSuffix,
    Body.emit,String.toList_append,a,b,d,e,f,g,h]

/-- All upper source syntax from the independent lexical grammar, not
just the particular fixtures, is admitted at its own full bytes. -/
theorem read_upper_syntax_written (d : UpperDoc) (l : d.Lex) :
    readUpperSyntax d.emit = some d := by
  have shape : '\n' ∉ d.form.receiver.toList ∧ ')' ∉ d.form.receiver.toList := by
    cases h : d.form with
    | field f =>
      have hf : f.Lex := by simpa [h,UpperForm.Lex] using l.2.2.2
      simpa [h,UpperForm.receiver] using field_clean hf
    | companion c v =>
      have hv : c.Lex ∧ v.Lex := by simpa [h,UpperForm.Lex] using l.2.2.2
      simpa [h,UpperForm.receiver] using nominal_clean hv.2
  have last : finalLine d.emit = some (d.form.extra ++ d.prelude,d.callLine) := by
    change finalLine ((d.form.extra ++ d.prelude) ++ "\n" ++ d.callLine ++ "\n") = _
    exact final_line_written _ _ (line_clean d l shape.1)
  have call := closed_call_written d l shape.2
  simp only [readUpperSyntax,last,call,Option.bind_eq_bind,Option.bind_some]
  cases h : d.form with
  | field f =>
    have hf : f.Lex := by simpa [h,UpperForm.Lex] using l.2.2.2
    have starts : (f.emit.toList.head? == some '{') = true := by
      simp [FieldLit.emit,String.toList_append]
    have hasMarker : upperEnvelopeMarker f.emit = true := by
      unfold upperEnvelopeMarker
      rw [starts]
      simp [FieldLit.emit,String.contains_char_eq,String.toList_append]
    simp only [h,UpperForm.receiver,UpperForm.extra,String.empty_append,starts,ite_true,
      hasMarker,Bool.not_true,Bool.false_eq_true,ite_false,
      read_field_written f hf.1 hf.2.1 hf.2.2.1,Option.bind_some]
    cases d
    cases h
    rfl
  | companion c v =>
    have hx : c.Lex ∧ v.Lex := by simpa [h,UpperForm.Lex] using l.2.2.2
    have hc := hx.1
    have hv := hx.2
    have nbrace : '{' ∉ v.owner.toList := identifier_avoids623 hv.1 _ (by decide)
    have falseStart : (v.emit.toList.head? == some '{') = false := by
      cases ne : v.owner.toList with
      | nil =>
        have ll := hv.1
        simp [identifier,ne] at ll
      | cons a as =>
        have diff : a ≠ '{' := by
          intro he
          apply nbrace
          simp [ne,he]
        simp [NomLit.emit,String.toList_append,ne,diff]
    let m := c.methodPrefix ++ c.method ++ c.memberSuffix
    let suffix := "\n" ++ d.prelude
    let tail := m ++ "\n" ++ suffix
    have clean := companion_lines_clean c hc
    have LF : "\n\n" = "\n" ++ "\n" := by decide
    have block : c.emit ++ "\n\n" ++ d.prelude = c.header ++ "\n" ++ tail := by
      simp only [CompanionLit.emit,m,tail,suffix,LF,String.append_assoc]
    have t₁ := splitFirst_after_clean_token623 '\n' [] c.header tail "\n" rfl clean.1
    have t₂ : splitFirst tail "\n" = some (m,suffix) :=
      splitFirst_after_clean_token623 '\n' [] m suffix "\n" rfl clean.2
    have raw := read_companion_written c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2.1 hc.2.2.2.2.2.2
    rw [show c.emit = c.header ++ "\n" ++ m by simp [CompanionLit.emit,m,String.append_assoc]] at raw
    have hasMarker : upperEnvelopeMarker v.emit = true := by
      unfold upperEnvelopeMarker
      rw [falseStart]
      simp [NomLit.emit,String.contains_char_eq,String.toList_append]
    have nom := read_nom_written v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    have blank : unframe suffix "\n" "" = some d.prelude := unframe_only_prefix623 _ _
    simp only [h,UpperForm.receiver,UpperForm.extra,hasMarker,Bool.not_true,
      falseStart,Bool.false_eq_true,ite_false,nom,Option.bind_some]
    rw [block, t₁, Option.bind_some, t₂, Option.bind_some, blank, Option.bind_some,
      raw, Option.bind_some]
    cases d
    cases h
    rfl

theorem read_upper_doc_written {bytes : ByteArray} {d : UpperDoc}
    (same : bytes = d.emit.toUTF8) (lex : d.Lex) :
    readUpperDoc bytes = some d := by
  rw [same]
  simp only [readUpperDoc,Option.bind_eq_bind,string_utf8_decodes,Option.bind_some,
    read_upper_syntax_written d lex]
  simp [lex]

private theorem old_argument_not_upper {a : WrittenArg} (l : a.lex = true) :
    upperEnvelopeMarker a.emit = false := by
  cases a with
  | atom n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by simpa [WrittenArg.lex,names] using l
    have a := identifier_avoids623 hn '\\' (by decide)
    have b := identifier_avoids623 ht '\\' (by decide)
    have c := identifier_avoids623 hn '}' (by decide)
    have d := identifier_avoids623 ht '}' (by decide)
    simp [upperEnvelopeMarker,WrittenArg.emit,String.contains_char_eq,String.toList_append,a,b,c,d]
  | direct c n =>
    have ⟨hc,hn⟩ : identifier c = true ∧ identifier n = true := by simpa [WrittenArg.lex,names] using l
    have a := identifier_avoids623 hc '\\' (by decide)
    have b := identifier_avoids623 hn '\\' (by decide)
    have c' := identifier_avoids623 hc '}' (by decide)
    have d := identifier_avoids623 hn '}' (by decide)
    simp [upperEnvelopeMarker,WrittenArg.emit,String.contains_char_eq,String.toList_append,a,b,c',d]
  | listed c n =>
    have ⟨hc,hn⟩ : identifier c = true ∧ identifier n = true := by simpa [WrittenArg.lex,names] using l
    have c' := identifier_avoids623 hc '}' (by decide)
    have d := identifier_avoids623 hn '}' (by decide)
    simp [upperEnvelopeMarker,WrittenArg.emit,String.contains_char_eq,String.toList_append,c',d]
  | record f c n =>
    have ⟨hf,hc,hn⟩ : identifier f = true ∧ identifier c = true ∧ identifier n = true := by
      simpa [WrittenArg.lex,names,and_assoc] using l
    have a := identifier_avoids623 hf '\\' (by decide)
    have b := identifier_avoids623 hc '\\' (by decide)
    have c' := identifier_avoids623 hn '\\' (by decide)
    simp [upperEnvelopeMarker,WrittenArg.emit,String.contains_char_eq,String.toList_append,a,b,c']

private theorem read_old_call_parts (c : Call2) (hn : identifier c.name = true)
    (hm : identifier c.method = true) (a : c.first.lex = true) (b : c.second.lex = true) :
    readCallLine c.emit = some (c.name,c.first.emit,c.method,c.second) := by
  let x₂ := c.method ++ " (" ++ c.second.emit
  let x₁ := c.first.emit ++ ")." ++ x₂
  let body := c.name ++ " = (" ++ x₁
  have frame : c.emit = "my " ++ body ++ ")" :=
    by simp [Call2.emit,body,x₁,x₂,String.append_assoc]
  have t₁ : splitFirst body " = (" = some (c.name,x₁) :=
    splitFirst_after_clean_token623 ' ' ['=',' ','('] c.name x₁ " = (" rfl
      (identifier_avoids623 hn ' ' (by decide))
  have t₂ : splitFirst x₁ ")." = some (c.first.emit,x₂) :=
    splitFirst_after_clean_token623 ')' ['.'] c.first.emit x₂ ")." rfl (argument_no_close a)
  have t₃ : splitFirst x₂ " (" = some (c.method,c.second.emit) :=
    splitFirst_after_clean_token623 ' ' ['('] c.method c.second.emit " (" rfl
      (identifier_avoids623 hm ' ' (by decide))
  rw [frame]
  simp only [readCallLine,unframe_append623,Option.bind_eq_bind,Option.bind_some,t₁,t₂,t₃,
    ident,hn,hm,ite_true,parseArg_written b]
  rfl

/-- The decision to enter the role branch is source grammar, not a caller
premise asserting that a particular candidate lookup has failed. -/
theorem old_canonical_forms_are_not_upper {bytes : ByteArray} {q : Nat} {f : Source2}
    (can : CanonicalMulti bytes q f) : readUpperDoc bytes = none := by
  obtain ⟨same,_,_,_,_,lex,_⟩ := can
  have ⟨hn,hm,ha,hb⟩ : identifier f.consumer.name = true ∧ identifier f.consumer.method = true ∧
      f.consumer.first.lex = true ∧ f.consumer.second.lex = true := by
    simpa [names,and_assoc] using lex
  have clean : '\n' ∉ f.consumer.emit.toList := by
    have n := identifier_avoids623 hn '\n' (by decide)
    have m := identifier_avoids623 hm '\n' (by decide)
    simp [Call2.emit,String.toList_append,n,m,argument_no_lf ha,argument_no_lf hb]
  let core := f.rows.map Row2.emit ++ [f.recursion.emit]
  let pre := String.intercalate "\n\n" (core ++ [f.producer.emit])
  have nonempty : core ≠ [] := by simp [core]
  have divided : f.emit = pre ++ "\n" ++ f.consumer.emit ++ "\n" := by
    change String.intercalate "\n\n" (f.rows.map Row2.emit ++
      [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]) ++ "\n" = _
    rw [show f.rows.map Row2.emit ++ [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit] =
      core ++ [f.producer.emit ++ "\n" ++ f.consumer.emit] by simp [core,List.append_assoc]]
    have split (x : String) :
        String.intercalate "\n\n" (core ++ [x]) = String.intercalate "\n\n" core ++ "\n\n" ++ x := by
      rw [String.intercalate_append_of_ne_nil nonempty (List.cons_ne_nil _ _)]
      simp [String.append_assoc]
    rw [split]
    dsimp only [pre]
    rw [split]
    simp only [String.append_assoc]
  have last : finalLine f.emit = some (pre,f.consumer.emit) := by
    rw [divided]
    exact final_line_written _ _ clean
  rw [same]
  simp only [readUpperDoc,Option.bind_eq_bind,string_utf8_decodes,Option.bind_some,
    readUpperSyntax,last,read_old_call_parts f.consumer hn hm ha hb,old_argument_not_upper ha,
    Bool.not_false,ite_true]
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
