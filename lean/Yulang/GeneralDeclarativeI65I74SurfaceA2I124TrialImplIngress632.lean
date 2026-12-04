import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialHeadIngress632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6500
set_option maxHeartbeats 900000

def implBodyLines632 (d : Impl2) : List String :=
  d.wheres.map Where2.emit ++ d.outputs.map outLine ++ d.body.toList.map multiBodyLine

theorem impl_spells_lines632 (d : Impl2) :
    d.emit = String.intercalate "\n" (d.header :: implBodyLines632 d) := by
  simp [Impl2.emit,implBodyLines632,List.append_assoc]

theorem prefix_partition632 (mark : String → Bool) (front rest : List String)
    (yes : ∀ s ∈ front, mark s = true) (no : ∀ s ∈ rest,mark s = false) :
    (front ++ rest).takeWhile mark = front := by
  induction front with
  | nil =>
    cases rest with
    | nil => rfl
    | cons s ss =>
      simp only [List.nil_append,List.takeWhile_cons,no s List.mem_cons_self,Bool.false_eq_true,ite_false]
  | cons s ss ih =>
    have tail := ih (fun t ht => yes t (List.mem_cons_of_mem _ ht))
    simp only [List.cons_append,List.takeWhile_cons,yes s List.mem_cons_self,ite_true,tail]

theorem map_written_parser632 {α : Type} (xs : List α) (emit : α → String)
    (read : String → Option α) (hit : ∀ a ∈ xs,read (emit a) = some a) :
    (xs.map emit).mapM read = some xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,List.mapM_cons,hit y List.mem_cons_self,Option.bind_eq_bind,Option.bind_some]
    rw [ih (fun a h => hit a (List.mem_cons_of_mem _ h))]
    rfl

theorem where_line_prefix632 (w : Where2) : w.emit.startsWith "    where " = true := by
  simp only [Where2.emit,String.append_assoc]
  exact starts_append623 _ _

theorem type_line_prefix632 (v : String × Rhs629) : (outLine v).startsWith "    type " = true := by
  simp only [outLine,I122.assocPrefix,String.append_assoc]
  exact starts_append623 _ _

theorem type_line_not_where632 (v : String × Rhs629) :
    (outLine v).startsWith "    where " = false := by
  rw [starts_reflect]
  simp [outLine,I122.assocPrefix,charStarts,String.toList_append,List.take]

theorem body_line_not_where632 (v : String × Body) :
    (multiBodyLine v).startsWith "    where " = false := by
  rw [starts_reflect]
  simp [multiBodyLine,charStarts,String.toList_append,List.take]

theorem body_line_not_type632 (v : String × Body) :
    (multiBodyLine v).startsWith "    type " = false := by
  rw [starts_reflect]
  simp [multiBodyLine,charStarts,String.toList_append,List.take]

/-- Local round trip through the isolated implementation parser for
every admitted written impl component. A where row is read from its
ordinary input list and optional named equality, not from a fabricated
selection receipt. -/
theorem fixed_trial_impl_exact632 (d : Impl2)
    (roleLex : identifier d.role = true)
    (headsLex : d.heads.all Pat.lex = true) (headNE : d.heads ≠ [])
    (whereRead : ∀ w ∈ d.wheres,parseWhereTrial w.emit = some w)
    (outLexes : d.outputs.all outLex = true)
    (bodyLexical : d.body.elim true bodyFieldLex = true) :
    parseImplTrial d.header (implBodyLines632 d) = some d := by
  let wh := d.wheres.map Where2.emit
  let outs := d.outputs.map outLine
  let bs := d.body.toList.map multiBodyLine
  let hs := String.intercalate " " (d.heads.map Pat.emit)
  let suffix := if d.wheres.isEmpty && d.outputs.isEmpty && d.body.isNone then "" else ":"
  have spelling : d.header = "impl " ++ (d.role ++ " " ++ hs) ++ suffix := by
    simp [Impl2.header,hs,suffix,String.append_assoc]
  have suf : (if (implBodyLines632 d).isEmpty then "" else ":") = suffix := by
    cases hw : d.wheres <;> cases ho : d.outputs <;> cases hb : d.body <;>
      simp [implBodyLines632,suffix,hw,ho,hb]
  have headSplit := splitFirst_after_clean_token623 ' ' [] d.role hs " " rfl
    (identifier_avoids623 roleLex ' ' (by decide))
  have wherePart : (implBodyLines632 d).takeWhile (·.startsWith "    where ") = wh := by
    change (wh ++ outs ++ bs).takeWhile _ = wh
    rw [List.append_assoc]
    apply prefix_partition632
    · intro s h
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      exact where_line_prefix632 w
    · intro s h
      rcases List.mem_append.mp h with o | b
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp o
        exact type_line_not_where632 p
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp b
        exact body_line_not_where632 p
  have whereDrop : (implBodyLines632 d).drop wh.length = outs ++ bs := by
    change (wh ++ outs ++ bs).drop wh.length = _
    rw [List.append_assoc]
    simp
  have typePart : (outs ++ bs).takeWhile (·.startsWith "    type ") = outs := by
    apply prefix_partition632
    · intro s h
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact type_line_prefix632 p
    · intro s h
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact body_line_not_type632 p
  have typeDrop : (outs ++ bs).drop outs.length = bs := by simp
  have whereOk : wh.mapM parseWhereTrial = some d.wheres := map_written_parser632 _ _ _ whereRead
  have typesOk : outs.mapM parseOut = some d.outputs :=
    map_written_parser632 _ _ _ (fun a ha => fixed_ordinary_output_exact632 _ (List.all_eq_true.mp outLexes a ha))
  have headOk : fixedTrialHeadReader632 hs = some d.heads := fixed_trial_heads_exact632 _ headsLex headNE
  have bodyOk : (match bs with
      | [] => some none
      | [s] => (fixedTrialBodyReader632 s).map some
      | _ => none) = some d.body := by
    cases h : d.body with
    | none => simp [bs,h]
    | some b =>
      have hb : bodyFieldLex b = true := by simpa [h] using bodyLexical
      simp [bs,h,fixed_trial_body_exact632 b hb]
  unfold parseImplTrial
  rw [suf,spelling,unframe_append623]
  simp only [Option.bind_eq_bind,Option.bind_some,headSplit,wherePart,whereDrop,typePart,typeDrop]
  change (do
    let b ← match bs with
      | [] => some none
      | [s] => (fixedTrialBodyReader632 s).map some
      | _ => none
    return Impl2.mk (← ident d.role) (← fixedTrialHeadReader632 hs)
      (← wh.mapM parseWhereTrial) (← outs.mapM parseOut) b) = some d
  simp only [bodyOk,Option.bind_eq_bind,Option.bind_some,ident,roleLex,ite_true,headOk,
    whereOk,typesOk,Option.pure_def]
  cases bS : bs with
  | nil =>
    simp only [bS] at bodyOk ⊢
    have eq := Option.some.inj bodyOk
    apply congrArg some
    calc
      Impl2.mk d.role d.heads d.wheres d.outputs none =
          Impl2.mk d.role d.heads d.wheres d.outputs d.body :=
        congrArg (Impl2.mk d.role d.heads d.wheres d.outputs) eq
      _ = d := by cases d; rfl
  | cons s ss =>
    cases ss with
    | nil =>
      simp only [bS] at bodyOk ⊢
      rw [bodyOk]
      cases d
      rfl
    | cons t ts =>
      simp only [bS] at bodyOk
      contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
