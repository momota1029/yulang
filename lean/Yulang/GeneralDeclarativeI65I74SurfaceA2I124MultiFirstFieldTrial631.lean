import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- An isolated repair trial, not a replacement of the frozen reader.
Consume only the first field separator at the current recursive level. -/
private def readFirstFieldAux : Nat → String → Option Pat
  | 0,_ => none
  | fuel+1,s => do
    if s.startsWith "(list " then
      return .list (← readFirstFieldAux fuel (← unframe s "(list " ")"))
    else if s.startsWith "({" then
      let (n,v) ← splitFirst (← unframe s "({" "})") ": "
      return .record (← ident n) (← readFirstFieldAux fuel v)
    else if s.startsWith "'" then
      return .var (← ident (← unframe s "'" ""))
    else
      return .nominal (← ident s)

def readFirstFieldTrial (s : String) : Option Pat :=
  readFirstFieldAux (s.utf8ByteSize+1) s

theorem first_field_trial_reads_counterexample_pattern :
    let p := Pat.record "n" (.record "m" (.var "a"))
    readFirstFieldTrial p.emit = some p := by decide +kernel

theorem first_field_trial_preserves_top_shape :
    let p := Pat.list (.record "next" (.var "a"))
    readFirstFieldTrial p.emit = parsePat p.emit := by decide +kernel

theorem first_field_trial_does_not_accept_malformed_field :
    readFirstFieldTrial "({n: ({m: })})" = none := by decide +kernel


set_option linter.unusedSimpArgs false

private theorem field_not_list (s : String) : ("({" ++ s).startsWith "(list " = false := by
  rw [starts_reflect]
  simp [charStarts,String.toList_append,List.take]

private theorem written_pattern_fuel (p : Pat) : p.weight ≤ p.emit.utf8ByteSize+1 := by
  induction p with
  | var v => simp [Pat.weight]
  | nominal n => simp [Pat.weight]
  | list t ih =>
    simp only [Pat.weight,Pat.emit,String.utf8ByteSize_append] at *
    have h : "(list ".utf8ByteSize = 6 := by decide
    omega
  | record f t ih =>
    simp only [Pat.weight,Pat.emit,String.utf8ByteSize_append] at *
    have h : "({".utf8ByteSize = 2 := by decide
    omega

private theorem parse_written_with_fuel (p : Pat) (fuel : Nat) (h : p.lex = true)
    (enough : p.weight ≤ fuel) : readFirstFieldAux fuel p.emit = some p := by
  induction p generalizing fuel with
  | var v =>
    cases fuel with
    | zero => simp [Pat.weight] at enough
    | succ n =>
      have hv : identifier v = true := h
      have no : '(' ∉ ("'" ++ v).toList := by avoidChar623
      have l := I122.starts_no_mark ("'" ++ v) "(list " '(' (by decide) no
      have r := I122.starts_no_mark ("'" ++ v) "({" '(' (by decide) no
      simp [Pat.emit,readFirstFieldAux,l,r,starts_append623,unframe_only_prefix623,ident,hv]
  | nominal u =>
    cases fuel with
    | zero => simp [Pat.weight] at enough
    | succ n =>
      have hu : identifier u = true := h
      have nl : '(' ∉ u.toList := by avoidChar623
      have nv : '\'' ∉ u.toList := by avoidChar623
      have l := I122.starts_no_mark u "(list " '(' (by decide) nl
      have r := I122.starts_no_mark u "({" '(' (by decide) nl
      have v := I122.starts_no_mark u "'" '\'' (by decide) nv
      simp [Pat.emit,readFirstFieldAux,l,r,v,ident,hu]
  | list t ih =>
    cases fuel with
    | zero => simp [Pat.weight] at enough
    | succ n =>
      have b : t.weight ≤ n := by simpa [Pat.weight] using enough
      have yes : ("(list " ++ t.emit ++ ")").startsWith "(list " = true := by
        rw [String.append_assoc,starts_append623]
      simp [Pat.emit,readFirstFieldAux,yes,unframe_append623,ih n h b]
  | record f t ih =>
    cases fuel with
    | zero => simp [Pat.weight] at enough
    | succ n =>
      obtain ⟨hf,ht⟩ : identifier f = true ∧ t.lex = true := by simpa [Pat.lex] using h
      have b : t.weight ≤ n := by simpa [Pat.weight] using enough
      let inside := f ++ ": " ++ t.emit
      have e : (Pat.record f t).emit = "({" ++ inside ++ "})" := by
        simp [Pat.emit,inside,String.append_assoc]
      have no : ("({" ++ inside ++ "})").startsWith "(list " = false := by
        rw [String.append_assoc,field_not_list]
      have yes : ("({" ++ inside ++ "})").startsWith "({" = true := by
        rw [String.append_assoc,starts_append623]
      have pair : splitFirst inside ": " = some (f,t.emit) :=
        splitFirst_after_clean_token623 ':' [' '] f t.emit ": " rfl (by avoidChar623)
      simp [e,readFirstFieldAux,no,yes,unframe_append623,pair,ident,hf,ih n ht b]

/-- The isolated repair handles the entire recursive written pattern
grammar admitted by the frozen lexical predicate. It is not mounted in
the original file decoder. -/
theorem first_field_trial_roundtrips_every_lexical_pattern (p : Pat) (h : p.lex = true) :
    readFirstFieldTrial p.emit = some p :=
  parse_written_with_fuel p _ h (written_pattern_fuel p)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
