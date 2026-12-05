import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Inert651

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

#print axioms receiver_exact
#print axioms consumer_line_exact
#print axioms occurrence_exact
#print axioms check651_resolved_iff
#print axioms check651_diagnostic_iff
#print axioms guard_exact
#print axioms reverse651
#print axioms scoped_diagnostic_occurrence_holds651
#print axioms input_only_iff651
#print axioms replace_unloaded_occurrence_equal651

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxRecDepth 9000
set_option maxHeartbeats 9000000

private theorem audit_atom_parse651 : parseArg "cobalt::blue" = some (.atom "cobalt" "blue") := by
  have a : "cobalt::blue".startsWith "[" = false := by decide +kernel
  have b : "cobalt::blue".startsWith "{" = false := by decide +kernel
  have c : "cobalt::blue".contains ':' = true := by
    rw [String.contains_char_eq]
    decide +kernel
  have d : split2 "cobalt::blue" "::" = some ("cobalt","blue") := by decide +kernel
  have e : ident "cobalt" = some "cobalt" := by decide +kernel
  have f : ident "blue" = some "blue" := by decide +kernel
  simp only [parseArg,a,b,c,d,e,f,Bool.false_eq_true,ite_false,ite_true,
    Option.bind_eq_bind,Option.bind_some]

private theorem audit_record_parse651 :
    parseArg "{slot: wind released}" = some (.record "slot" "wind" "released") := by
  have a : "{slot: wind released}".startsWith "[" = false := by decide +kernel
  have b : "{slot: wind released}".startsWith "{" = true := by decide +kernel
  have c : unframe "{slot: wind released}" "{" "}" = some "slot: wind released" := by decide +kernel
  have d : split2 "slot: wind released" ": " = some ("slot","wind released") := by decide +kernel
  have e : parseCallNames "wind released" = some ("wind","released") := by decide +kernel
  have f : ident "slot" = some "slot" := by decide +kernel
  simp only [parseArg,a,b,c,d,e,f,Bool.false_eq_true,ite_false,ite_true,
    Option.bind_eq_bind,Option.bind_some]

private theorem audit_line_parser651 :
    readCallLine "my answer = ({slot: wind released}).render (cobalt::blue)" =
      some ("answer","{slot: wind released}","render",.atom "cobalt" "blue") := by
  have a : unframe "my answer = ({slot: wind released}).render (cobalt::blue)" "my " ")" =
      some "answer = ({slot: wind released}).render (cobalt::blue" := by decide +kernel
  have b : splitFirst "answer = ({slot: wind released}).render (cobalt::blue" " = (" =
      some ("answer","{slot: wind released}).render (cobalt::blue") := by decide +kernel
  have c : splitFirst "{slot: wind released}).render (cobalt::blue" ")." =
      some ("{slot: wind released}","render (cobalt::blue") := by decide +kernel
  have d : splitFirst "render (cobalt::blue" " (" = some ("render","cobalt::blue") := by decide +kernel
  have e : ident "answer" = some "answer" := by decide +kernel
  have f : ident "render" = some "render" := by decide +kernel
  simp only [readCallLine,Option.bind_eq_bind,a,b,c,d,e,f,audit_atom_parse651,Option.bind_some]
  rfl

theorem audited_call_line651 :
    ConsumerLineWritten "my answer = ({slot: wind released}).render (cobalt::blue)" := by
  refine ⟨"answer","{slot: wind released}","render",.atom "cobalt" "blue",
    audit_line_parser651,by decide +kernel,?_⟩
  exact Or.inl ⟨.record "slot" "wind" "released",audit_record_parse651,by decide +kernel⟩

theorem audited_plain_line651 : ¬ ConsumerLineWritten "my answer = true" := by
  intro authored
  have got := (consumer_line_exact _).mpr authored
  have notCall : readsConsumerLine "my answer = true" = false := by decide +kernel
  rw [notCall] at got
  contradiction

#print axioms audited_call_line651
#print axioms audited_plain_line651
