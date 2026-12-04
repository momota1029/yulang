import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialImplIngress632
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 6500
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

/-- The pinned role parser and the pinned trial impl parser use
definitionally the same one-line method-body reader at arity two. -/
def fixedRoleBodyReader632 : String → Option (String × Body) := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I124MultiSource631" "parseMultiBody"

theorem fixed_role_body_reader_agrees632 (s : String) :
    fixedRoleBodyReader632 s = fixedTrialBodyReader632 s := by
  rfl

theorem ends_with_written_tail632 (pref tail : String) :
    (pref ++ tail).endsWith tail = true := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff]
  exact ⟨pref.toList,by simp [String.toList_append]⟩

theorem fixed_role_type_prefix632 (a : String × Option String) :
    (typeLine a).startsWith "    type " = true := by
  cases a with
  | mk n v =>
    cases v <;> simp only [typeLine,I122.assocPrefix,String.append_assoc] <;>
      exact starts_append623 _ _

theorem fixed_role_type_not_where632 (a : String × Option String) :
    (typeLine a).startsWith "    where " = false := by
  cases a with
  | mk n v => cases v <;>
    rw [starts_reflect] <;>
    simp [typeLine,I122.assocPrefix,charStarts,String.toList_append,List.take]

def roleBodyLines632 (r : Role2) : List String :=
  r.declaration.types.map typeLine ++ [r.signature] ++
    r.declaration.defaultBody.toList.map (if r.arity = 2 then multiBodyLine else bodyLine)

theorem role_spells_lines632 (r : Role2) :
    r.emit = String.intercalate "\n" (r.header :: roleBodyLines632 r) := by
  simp [Role2.emit,roleBodyLines632,List.append_assoc]

theorem role_header_is_binary632 (r : Role2) (arity : r.arity = 2) :
    r.header.endsWith " 'x 'y:" = true := by
  have e : r.header = ("role " ++ r.declaration.name) ++ " 'x 'y:" := by simp [Role2.header,arity]
  rw [e,ends_with_written_tail632]

private theorem role_signature_not_type (r : Role2) :
    r.signature.startsWith "    type " = false := by
  rw [starts_reflect]
  simp [Role2.signature,charStarts,String.toList_append,List.take]

/-- The unchanged binary role header and the exact associated/method
lines are read back without interpreting a method as an ordinary input. -/
theorem binary_role_ingress632 (r : Role2) (arity : r.arity = 2)
    (lex : declLex (.role r.declaration) = true) :
    parseRole2 r.header (roleBodyLines632 r) = some r := by
  let d := r.declaration
  obtain ⟨⟨nms,tl⟩,bl⟩ : (names [d.name,d.method,d.returns] = true ∧
      d.types.all (fun p => identifier p.1 && p.2.elim true identifier) = true) ∧
      d.defaultBody.elim true bodyFieldLex = true := by simpa [declLex] using lex
  obtain ⟨hn,hm,ht⟩ : identifier d.name = true ∧ identifier d.method = true ∧ identifier d.returns = true := by
    simpa [names,and_assoc] using nms
  let ts := d.types.map typeLine
  let bs := d.defaultBody.toList.map multiBodyLine
  have headEq : r.header = "role " ++ d.name ++ " 'x 'y:" := by simp [Role2.header,d,arity]
  have sigEq : r.signature = "    our x." ++ (d.method ++ ": 'y -> " ++ d.returns) := by
    simp [Role2.signature,d,arity,String.append_assoc]
  have tailEq : roleBodyLines632 r = ts ++ (r.signature::bs) := by
    simp [roleBodyLines632,arity,ts,bs,d,List.append_assoc]
  have tsRead := map_written_parser632 d.types typeLine I122.parseRoleAssoc
    (fun a ha => fixed_role_associated_type_exact632 a (List.all_eq_true.mp tl a ha))
  have part : (roleBodyLines632 r).takeWhile (·.startsWith "    type ") = ts := by
    rw [tailEq]
    apply prefix_partition632
    · intro s h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact fixed_role_type_prefix632 a
    · intro s h
      rcases List.mem_cons.mp h with rfl | h
      · exact role_signature_not_type r
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact body_line_not_type632 a
  have rest : (roleBodyLines632 r).drop ts.length = r.signature::bs := by rw [tailEq]; simp
  have sig := splitFirst_after_clean_token623 ':' [' ','\'','y',' ','-','>',' ']
    d.method d.returns ": 'y -> " rfl (identifier_avoids623 hm ':' (by decide))
  have endOk := role_header_is_binary632 r arity
  have endOkText : ("role " ++ d.name ++ " 'x 'y:").endsWith " 'x 'y:" = true :=
    ends_with_written_tail632 _ _
  unfold parseRole2
  simp only [endOk,ite_true,headEq,endOkText,unframe_append623,Option.bind_eq_bind,Option.bind_some,ident,hn,
    part,rest,sigEq,unframe_only_prefix623,sig,show (2:Nat) = 2 from rfl]
  change (do
    let b ← match bs with
      | [] => some none
      | [s] => (fixedRoleBodyReader632 s).map some
      | _ => none
    return Role2.mk (Role629.mk d.name (← ts.mapM I122.parseRoleAssoc)
      (← ident d.method) (← ident d.returns) b) 2) = some r
  cases bo : d.defaultBody with
  | none =>
    simp only [bs,bo,Option.toList_none,List.map_nil,ts,tsRead,Option.bind_eq_bind,Option.bind_some,
      ident,hm,ht,ite_true,Option.pure_def]
    have e : Role2.mk (Role629.mk d.name d.types d.method d.returns d.defaultBody) 2 = r := by
      rw [← arity]
    simpa [bo] using congrArg some e
  | some b =>
    have bLex : bodyFieldLex b = true := by simpa [bo] using bl
    have pb : fixedRoleBodyReader632 (multiBodyLine b) = some b := by
      rw [fixed_role_body_reader_agrees632]
      exact fixed_trial_body_exact632 b bLex
    simp only [bs,bo,Option.toList_some,List.map_cons,List.map_nil,pb,Option.map_some,ts,tsRead,
      Option.bind_eq_bind,Option.bind_some,ident,hm,ht,ite_true,Option.pure_def]
    have e : Role2.mk (Role629.mk d.name d.types d.method d.returns d.defaultBody) 2 = r := by
      rw [← arity]
    simpa [bo] using congrArg some e

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
