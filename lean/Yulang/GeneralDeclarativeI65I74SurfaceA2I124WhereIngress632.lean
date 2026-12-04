import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

private theorem pat_no_comma (p : Pat) (h : p.lex = true) : ',' ∉ p.emit.toList := by
  induction p with
  | var n =>
    have hn : identifier n = true := h
    unfold Pat.emit
    avoidChar623
  | nominal n =>
    exact identifier_avoids623 h ',' (by decide)
  | list p ih =>
    have hp := ih h
    unfold Pat.emit
    avoidChar623
  | record f p ih =>
    have ⟨hf,hh⟩ : identifier f = true ∧ p.lex = true := by simpa [Pat.lex] using h
    have hp := ih hh
    unfold Pat.emit
    avoidChar623

private theorem pat_no_equal (p : Pat) (h : p.lex = true) : '=' ∉ p.emit.toList := by
  induction p with
  | var n =>
    have hn : identifier n = true := h
    unfold Pat.emit
    avoidChar623
  | nominal n =>
    exact identifier_avoids623 h '=' (by decide)
  | list p ih =>
    have hp := ih h
    unfold Pat.emit
    avoidChar623
  | record f p ih =>
    have ⟨hf,hh⟩ : identifier f = true ∧ p.lex = true := by simpa [Pat.lex] using h
    have hp := ih hh
    unfold Pat.emit
    avoidChar623

private theorem comma_intercalate (ss : List String) (nn : ss ≠ [])
    (clean : ∀ s ∈ ss,',' ∉ s.toList) :
      splitAll (String.intercalate ", " ss) ", " = ss := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    cases ss with
    | nil =>
      rw [String.intercalate_singleton]
      exact splitAll_clean_token623 ',' [' '] s ", " rfl (clean s (by simp))
    | cons t ts =>
      rw [String.intercalate_cons_cons]
      have headClean := clean s List.mem_cons_self
      have tailClean : ∀ k ∈ t::ts, ',' ∉ k.toList :=
        fun k hk => clean k (List.mem_cons_of_mem _ hk)
      rw [splitAll_after_clean_token623 ',' [' '] s _ ", " rfl headClean,ih (by simp) tailClean]

private theorem take_input_prefix (xs ys : List String)
    (px : ∀ s ∈ xs, (!s.contains '=') = true)
    (py : ∀ s ∈ ys, (!s.contains '=') = false) :
    (xs ++ ys).takeWhile (fun s => !s.contains '=') = xs := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.nil_append,List.takeWhile_cons,py y List.mem_cons_self,Bool.false_eq_true,ite_false]
  | cons x xs ih =>
    have head := px x List.mem_cons_self
    have tail := ih (fun s hs => px s (List.mem_cons_of_mem _ hs))
    simp only [List.cons_append,List.takeWhile_cons,head,ite_true,tail]

private theorem read_input_patterns (ps : List Pat) (h : ps.all Pat.lex = true) :
    (ps.map Pat.emit).mapM readFirstFieldTrial = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ⟨pLex,psLex⟩ : p.lex = true ∧ ps.all Pat.lex = true := by simpa using h
    simp [List.mapM_cons,first_field_trial_roundtrips_every_lexical_pattern p pLex,ih psLex]

/-- Repaired where-ingress for every nonempty list of written ordinary
inputs (of any length) with zero or one named associated equality, in
their exact original order. The named RHS is not parsed as a pattern.
Role arity and Paterson are deliberately outside this lexical theorem. -/
theorem parse_where_trial_written632 (w : Where2)
    (roleLex : identifier w.role = true) (argsLex : w.args.all Pat.lex = true)
    (nonempty : w.args ≠ [])
    (namedLex : w.named.elim true (fun (n,r) => identifier n && rhsLex r) = true) :
    parseWhereTrial w.emit = some w := by
  let xs := w.args.map Pat.emit
  let ys := w.named.toList.map (fun (n,x) => n ++ " = " ++ x.emit)
  let body := String.intercalate ", " (xs ++ ys)
  let ask := w.role ++ "(" ++ body
  have spell : w.emit = "    where " ++ ask ++ ")" := rfl
  have head := splitFirst_after_clean_token623 '(' [] w.role body "(" rfl (by avoidChar623)
  have any : xs ++ ys ≠ [] := by
    intro ee
    exact nonempty (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp ee).1)
  have cClean : ∀ s ∈ xs ++ ys, ',' ∉ s.toList := by
    intro s hs
    rcases List.mem_append.mp hs with ordinary | named
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ordinary
      exact pat_no_comma p (List.all_eq_true.mp argsLex p hp)
    · obtain ⟨⟨n,r⟩,hn,rfl⟩ := List.mem_map.mp named
      have namedEq : w.named = some (n,r) := by simpa using hn
      have ⟨nLex,rx⟩ : identifier n = true ∧ rhsLex r = true := by
        simpa [namedEq] using namedLex
      have rv : r.names = true := by cases r <;> exact rx
      avoidChar623
  have takeAll := take_input_prefix xs ys (by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    have hn := pat_no_equal p (List.all_eq_true.mp argsLex p hp)
    simp [String.contains_char_eq,hn]) (by
    intro s hs
    obtain ⟨⟨n,r⟩,_,rfl⟩ := List.mem_map.mp hs
    simp [String.contains_char_eq,String.toList_append])
  have dropAll : (xs ++ ys).drop xs.length = ys := by simp
  have parts : splitAll body ", " = xs ++ ys := comma_intercalate _ any cClean
  have parsedInputs : xs.mapM readFirstFieldTrial = some w.args := read_input_patterns _ argsLex
  cases ww : w.named with
  | none =>
    have y0 : ys = [] := by simp [ys,ww]
    unfold parseWhereTrial
    rw [spell,unframe_append623]
    simp only [Option.bind_eq_bind,Option.bind_some,show splitFirst ask "(" = some (w.role,body) from head,ident,roleLex,ite_true,parts,takeAll,
      dropAll,y0,parsedInputs,Option.pure_def]
    cases w
    simp_all
  | some nR =>
    obtain ⟨n,r⟩ := nR
    have y0 : ys = [n ++ " = " ++ r.emit] := by simp [ys,ww]
    have ⟨hn,rr⟩ : identifier n = true ∧ rhsLex r = true := by simpa [ww] using namedLex
    have hnR : r.names = true := by cases r <;> exact rr
    have eq := split2_clean_tokens623 ' ' ['=',' '] n r.emit " = " rfl (by avoidChar623) (by avoidChar623)
    unfold parseWhereTrial
    rw [spell,unframe_append623]
    simp only [Option.bind_eq_bind,Option.bind_some,show splitFirst ask "(" = some (w.role,body) from head,ident,roleLex,ite_true,parts,takeAll,
      dropAll,y0,eq,hn,rhs_emit_roundtrip623 r hnR,parsedInputs,Option.pure_def]
    cases w
    simp_all <;> simp [rhs_emit_roundtrip623 r hnR]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
