import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Read652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

/-- Real written caller round-trip without matching a candidate or requiring
a row model. Argument is the source binding, not its synthesized row. -/
theorem call_written (c : RowCall) (hb : identifier c.binding = true)
    (hr : c.receiver.lex = true) (hm : identifier c.method = true)
    (ha : identifier c.argument = true) :
    readCall c.text = some c := by
  let s₂ := c.method ++ " (" ++ c.argument
  let s₁ := c.receiver.emit ++ ")." ++ s₂
  let body := c.binding ++ " = (" ++ s₁
  have e : c.text = "my " ++ body ++ ")" := by
    simp [RowCall.text,RowCall.prefix,callPrefix,body,s₁,s₂,String.append_assoc]
  have first := splitFirst_after_clean_token623 ' ' ['=',' ','('] c.binding s₁ " = (" rfl (by avoidChar623)
  have second := splitFirst_after_clean_token623 ')' ['.'] c.receiver.emit s₂ ")." rfl (argument_no_close hr)
  have third := splitFirst_after_clean_token623 ' ' ['('] c.method c.argument " (" rfl (by avoidChar623)
  have arg := parseArg_written hr
  rw [e]
  simp [readCall,unframe_append623,body,s₁,s₂,first,second,third,arg,ident,hb,hm,ha,e]

theorem act_written (fam op : String) (hf : identifier fam = true)
    (ho : identifier op = true) :
    readAct (actText fam op) = some (fam,op) := by
  let s := fam ++ ":\n    our " ++ op
  have frame : actText fam op = "act " ++ s ++ ": () -> bool" := by
    simp [actText,s,String.append_assoc]
  have tok := splitFirst_after_clean_token623 ':' ['\n',' ',' ',' ',' ','o','u','r',' ']
    fam op ":\n    our " rfl (by avoidChar623)
  rw [frame]
  simp [readAct,unframe_append623,s,tok,ident,hf,ho,frame]

theorem operation_body_written (fam op : String) (hf : identifier fam = true)
    (ho : identifier op = true) :
    readBodyRow (BodyRow.operation fam op).text = some (.operation fam op) := by
  have split := split2_clean_tokens623 ':' [':'] fam op "::" rfl (by avoidChar623) (by avoidChar623)
  have notPure : ((fam ++ "::" ++ op ++ "()") == "true") = false := by
    apply Bool.eq_false_iff.mpr
    intro contradictionText
    have same := beq_iff_eq.mp contradictionText
    have col : ':' ∈ (fam ++ "::" ++ op ++ "()").toList := by
      simp [String.toList_append]
    rw [same] at col
    simp at col
  simp [readBodyRow,BodyRow.text,notPure,unframe_only_suffix623,split,ident,hf,ho]

theorem body_written (b : BodyRow)
    (lexical : match b with
      | .pure => True
      | .operation fam op => identifier fam = true ∧ identifier op = true) :
    readBodyRow b.text = some b := by
  cases b with
  | pure => rfl
  | operation fam op => exact operation_body_written fam op lexical.1 lexical.2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
