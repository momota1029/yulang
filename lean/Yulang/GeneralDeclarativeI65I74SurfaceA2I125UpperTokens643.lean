import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperSyntax643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

theorem read_string_written (s : String) (h : literalOK s) :
    readString (Body.string s).emit = some s := by
  have clean : s.toList.all (fun c => c != '"' && c != '\\' && c != '\n') = true := by
    apply List.all_eq_true.mpr
    intro c hc
    have a : c ≠ '"' := fun j => h.1 (j ▸ hc)
    have b : c ≠ '\\' := fun j => h.2.1 (j ▸ hc)
    have c' : c ≠ '\n' := fun j => h.2.2 (j ▸ hc)
    simp [a,b,c']
  unfold readString parseBody
  rw [show (Body.string s).emit = "\"" ++ s ++ "\"" by simp [Body.emit],
      unframe_append623]
  simp only [clean,ite_true,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem read_field_written (f : FieldLit) (n : identifier f.field = true)
    (b : identifier f.binder = true) (s : literalOK f.body) :
    readField f.emit = some f := by
  let bs := (Body.string f.body).emit
  let body := f.binder ++ " -> " ++ bs
  have t₁ := splitFirst_after_clean_token623 ':' [' ','\\'] f.field body ": \\" rfl (by avoidChar623)
  have t₂ : splitFirst body " -> " = some (f.binder,bs) :=
    splitFirst_after_clean_token623 ' ' ['-','>',' '] f.binder bs " -> " rfl
      (identifier_avoids623 b ' ' (by decide))
  have e : f.emit = "{" ++ (f.field ++ ": \\" ++ body) ++ "}" := by
    simp [FieldLit.emit,body,bs,String.append_assoc]
  rw [e]
  simp only [readField,unframe_append623,Option.bind_eq_bind,Option.bind_some,t₁,t₂,ident,n,ite_true,b,ite_true,
    show readString bs = some f.body from read_string_written _ s]
  cases f
  rfl

theorem read_nom_written (v : NomLit) (n : identifier v.owner = true)
    (l : identifier v.label = true) (i : identifier v.inputEnum = true)
    (t : identifier v.tag = true) : readNom v.emit = some v := by
  let a := v.inputEnum ++ "::" ++ v.tag
  let p := v.label ++ ": " ++ a
  have t₁ := splitFirst_after_clean_token623 ' ' ['{',' '] v.owner p " { " rfl (by avoidChar623)
  have t₂ : splitFirst p ": " = some (v.label,a) :=
    splitFirst_after_clean_token623 ':' [' '] v.label a ": " rfl
      (identifier_avoids623 l ':' (by decide))
  have t₃ : splitFirst a "::" = some (v.inputEnum,v.tag) :=
    splitFirst_after_clean_token623 ':' [':'] v.inputEnum v.tag "::" rfl
      (identifier_avoids623 i ':' (by decide))
  have e : v.emit = (v.owner ++ " { " ++ p) ++ " }" := by
    simp [NomLit.emit,a,p,String.append_assoc]
  rw [e]
  simp only [readNom,unframe_only_suffix623,Option.bind_eq_bind,Option.bind_some,t₁,t₂,t₃,ident,n,ite_true,l,ite_true,
    i,ite_true,t,ite_true]
  cases v
  rfl

private theorem read_companion_header_written (d : CompanionLit)
    (n : identifier d.owner = true) (l : identifier d.label = true)
    (i : identifier d.inputEnum = true) :
    readCompanionHeader d.header = some (d.owner,d.label,d.inputEnum) := by
  let typ := d.label ++ ": " ++ d.inputEnum
  let structureHead := d.owner ++ " { " ++ typ
  have frame : unframe d.header "struct " " } with:" = some structureHead := by
    have e : d.header = "struct " ++ structureHead ++ " } with:" := by
      simp [CompanionLit.header,structureHead,typ,String.append_assoc]
    rw [e,unframe_append623]
  have t₁ : splitFirst structureHead " { " = some (d.owner,typ) :=
    splitFirst_after_clean_token623 ' ' ['{',' '] d.owner typ " { " rfl
      (identifier_avoids623 n ' ' (by decide))
  have t₂ : splitFirst typ ": " = some (d.label,d.inputEnum) :=
    splitFirst_after_clean_token623 ':' [' '] d.label d.inputEnum ": " rfl
      (identifier_avoids623 l ':' (by decide))
  simp only [readCompanionHeader,frame,Option.bind_eq_bind,Option.bind_some,t₁,t₂,ident,n,l,i,ite_true]
  rfl

private theorem read_companion_method_written (d : CompanionLit)
    (r : identifier d.receiverBinder = true) (nm : identifier d.method = true)
    (a : identifier d.argumentBinder = true) (s : literalOK d.body) :
    readCompanionMethod (d.methodPrefix ++ d.method ++ d.memberSuffix) =
      some (d.receiverBinder,d.method,d.argumentBinder,d.body) := by
  let body := (Body.string d.body).emit
  let b1 := d.argumentBinder ++ " = " ++ body
  let b2 := d.method ++ " " ++ b1
  let line := d.methodPrefix ++ d.method ++ d.memberSuffix
  have t₃ := splitFirst_after_clean_token623 '.' [] d.receiverBinder b2 "." rfl
    (identifier_avoids623 r '.' (by decide))
  have t₄ : splitFirst b2 " " = some (d.method,b1) :=
    splitFirst_after_clean_token623 ' ' [] d.method b1 " " rfl
      (identifier_avoids623 nm ' ' (by decide))
  have t₅ : splitFirst b1 " = " = some (d.argumentBinder,body) :=
    splitFirst_after_clean_token623 ' ' ['=',' '] d.argumentBinder body " = " rfl
      (identifier_avoids623 a ' ' (by decide))
  have bodyFrame : unframe line "    our " "" = some (d.receiverBinder ++ "." ++ b2) := by
    have e : line = "    our " ++ (d.receiverBinder ++ "." ++ b2) := by
      simp [line,CompanionLit.methodPrefix,CompanionLit.memberSuffix,b2,b1,body,String.append_assoc]
    rw [e,unframe_only_prefix623]
  change readCompanionMethod line = _
  simp only [readCompanionMethod,bodyFrame,Option.bind_eq_bind,Option.bind_some,t₃,t₄,t₅,ident,
    r,nm,a,ite_true,show readString body = some d.body from read_string_written _ s]
  rfl

theorem read_companion_written (d : CompanionLit)
    (n : identifier d.owner = true) (l : identifier d.label = true)
    (i : identifier d.inputEnum = true) (r : identifier d.receiverBinder = true)
    (nm : identifier d.method = true) (a : identifier d.argumentBinder = true)
    (s : literalOK d.body) : readCompanion d.emit = some d := by
  let line := d.methodPrefix ++ d.method ++ d.memberSuffix
  have nl : '\n' ∉ d.header.toList := by
    simp only [CompanionLit.header,String.toList_append,List.mem_append]
    have u := identifier_avoids623 n '\n' (by decide)
    have v := identifier_avoids623 l '\n' (by decide)
    have w := identifier_avoids623 i '\n' (by decide)
    simp [u,v,w]
  have t := splitFirst_after_clean_token623 '\n' [] d.header line "\n" rfl nl
  have u := read_companion_header_written d n l i
  have v : readCompanionMethod line = some (d.receiverBinder,d.method,d.argumentBinder,d.body) :=
    read_companion_method_written d r nm a s
  have e : d.emit = d.header ++ "\n" ++ line := by
    simp [CompanionLit.emit,line,String.append_assoc]
  rw [e]
  unfold readCompanion
  simp only [Option.bind_eq_bind]
  rw [t, Option.bind_some]
  rw [u, Option.bind_some]
  rw [v, Option.bind_some]
  cases d
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
