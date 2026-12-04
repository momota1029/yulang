import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialRowFraming632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def isBinaryRoleRow632 : Row2 → Bool
  | .role _ => true
  | _ => false

def thisBinaryRoleName632 : Row2 → Option String
  | .role r => some r.declaration.name
  | _ => none

private theorem legacy_ending_not_binary632 (pre : String) :
    (pre ++ " 'x:").endsWith " 'x 'y:" = false := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
  simp only [String.copy_toSlice,String.toList_append]
  rintro ⟨front,h⟩
  have x := congrArg (fun l : List Char => l.reverse.take 2) h
  simp [List.reverse_append,List.take] at x

theorem binary_dispatch_exact632 (r : Row2) (lex : r.lex = true) :
    declaresMulti r.emit = isBinaryRoleRow632 r := by
  obtain ⟨head,rest,fr,st⟩ := trial_row_head_shapes632 r
  unfold declaresMulti
  rw [trial_row_split_lines632 r lex,fr]
  simp only [List.headD_cons]
  cases r with
  | legacy d =>
    cases d with
    | enum n t =>
      have no : (Row2.legacy (.enum n t)).emit.startsWith "role " = false := by
        cases hs : (Row2.legacy (.enum n t)).emit.startsWith "role " with
        | false => rfl
        | true => exact False.elim (st.mp hs)
      simp [no,isBinaryRoleRow632]
    | role r =>
      have hh : head = r.header := by
        have e : trialRowLines632 (.legacy (.role r)) = r.lines := rfl
        rw [e] at fr
        simpa [Role629.lines,List.append_assoc] using congrArg (fun v => v.headD "") fr.symm
      have no : r.header.endsWith " 'x 'y:" = false := by
        simp only [Role629.header]
        exact legacy_ending_not_binary632 _
      simp [hh,no,isBinaryRoleRow632]
    | impl d =>
      have no : (Row2.legacy (.impl d)).emit.startsWith "role " = false := by
        cases hs : (Row2.legacy (.impl d)).emit.startsWith "role " with
        | false => rfl
        | true => exact False.elim (st.mp hs)
      simp [no,isBinaryRoleRow632]
  | role r =>
    have hh : head = r.header := by
      have e : trialRowLines632 (.role r) = r.header :: roleBodyLines632 r := rfl
      exact List.cons.inj (fr.symm.trans e) |>.1
    have yes : (Row2.role r).emit.startsWith "role " = true := st.mpr trivial
    have ar := (binary_lex_role632 r lex).1
    simp [hh,yes,role_header_is_binary632 r ar,isBinaryRoleRow632]
  | impl d =>
    have no : (Row2.impl d).emit.startsWith "role " = false := by
      cases hs : (Row2.impl d).emit.startsWith "role " with
      | false => rfl
      | true => exact False.elim (st.mp hs)
    simp [no,isBinaryRoleRow632]

private theorem split_first_keyword632 (keyword tail : String)
    (k : ' ' ∉ keyword.toList) :
    splitFirst (keyword ++ " " ++ tail) " " = some (keyword,tail) :=
  splitFirst_after_clean_token623 ' ' [] keyword tail " " rfl k

private theorem sees_impl_role632 (role tail : String) (roleLex : identifier role = true)
    (known : List String) :
    (match splitFirst ("impl " ++ (role ++ " " ++ tail)) " " with
    | some ("impl",rest) => match splitFirst rest " " with
      | some (name,_) => known.contains name
      | none => false
    | _ => false) = known.contains role := by
  rw [show splitFirst ("impl " ++ (role ++ " " ++ tail)) " " =
    some ("impl",role ++ " " ++ tail) from split_first_keyword632 "impl" _ (by decide)]
  simp only [split_first_keyword632 role tail (identifier_avoids623 roleLex ' ' (by decide))]

theorem new_impl_dispatch_exact632 (d : Impl2) (lex : (Row2.impl d).lex = true)
    (known : List String) : implOfRole (Row2.impl d).emit known = known.contains d.role := by
  have name : identifier d.role = true := by
    simp only [Row2.lex,Bool.and_eq_true] at lex
    exact lex.1.1.1.1
  unfold implOfRole
  rw [trial_row_split_lines632 _ lex]
  simp only [trialRowLines632,List.headD_cons]
  let tail := String.intercalate " " (d.heads.map Pat.emit) ++
    (if d.wheres.isEmpty && d.outputs.isEmpty && d.body.isNone then "" else ":")
  have e : d.header = "impl " ++ (d.role ++ " " ++ tail) := by
    simp [Impl2.header,tail,String.append_assoc]
  have p := split_first_keyword632 "impl" (d.role ++ " " ++ tail) (by decide)
  have q := split_first_keyword632 d.role tail (identifier_avoids623 name ' ' (by decide))
  rw [e]
  try dsimp only
  rw [show splitFirst ("impl " ++ (d.role ++ " " ++ tail)) " " = _ from p]
  simp only [q]

theorem old_impl_dispatch_exact632 (d : Impl629)
    (lex : (Row2.legacy (.impl d)).lex = true) (known : List String) :
    implOfRole (Row2.legacy (.impl d)).emit known = known.contains d.role := by
  have name : identifier d.role = true := by
    simp only [Row2.lex,declLex,Bool.and_eq_true,names,List.all_cons,List.all_nil,Bool.and_true] at lex
    exact lex.1.1.1.1
  unfold implOfRole
  rw [trial_row_split_lines632 _ lex]
  have ls : trialRowLines632 (.legacy (.impl d)) =
      d.header :: (d.scopes.map Scope.emit ++ d.outputs.map outLine ++ d.body.toList.map bodyLine) := by
    simp [trialRowLines632,show fixedLegacyLines632 (.impl d) = d.lines from rfl,Impl629.lines,List.append_assoc]
  rw [ls,List.headD_cons]
  let tail := d.head.emit ++ (if d.scopes.isEmpty && d.outputs.isEmpty && d.body.isNone then "" else ":")
  have e : d.header = "impl " ++ (d.role ++ " " ++ tail) := by
    simp [Impl629.header,tail,String.append_assoc]
  have p := split_first_keyword632 "impl" (d.role ++ " " ++ tail) (by decide)
  have q := split_first_keyword632 d.role tail (identifier_avoids623 name ' ' (by decide))
  rw [e]
  try dsimp only
  rw [show splitFirst ("impl " ++ (d.role ++ " " ++ tail)) " " = _ from p]
  simp only [q]

theorem old_nonimpl_dispatch632 (d : Decl629) (lex : (Row2.legacy d).lex = true)
    (notImpl : ∀ i : Impl629, d ≠ .impl i) (known : List String) :
    implOfRole (Row2.legacy d).emit known = false := by
  unfold implOfRole
  rw [trial_row_split_lines632 _ lex]
  cases d with
  | enum n t =>
    have ls : trialRowLines632 (.legacy (.enum n t)) = [(Decl629.enum n t).emit] := rfl
    rw [ls,List.headD_cons]
    have e : (Decl629.enum n t).emit = "enum " ++ (n ++ (" = " ++ t)) := by
      change (Row.enum n t).emit = _
      simp [Row.emit,String.append_assoc]
    rw [e]
    try dsimp only
    rw [show splitFirst ("enum " ++ (n ++ (" = " ++ t))) " " =
      some ("enum",n ++ (" = " ++ t)) from split_first_keyword632 "enum" _ (by decide)]
    rfl
  | role r =>
    have ls : trialRowLines632 (.legacy (.role r)) =
        r.header :: (r.types.map typeLine ++ [r.signature] ++ r.defaultBody.toList.map bodyLine) := by
      simp [trialRowLines632,show fixedLegacyLines632 (.role r) = r.lines from rfl,Role629.lines,List.append_assoc]
    rw [ls,List.headD_cons]
    rw [show r.header = "role " ++ (r.name ++ " 'x:") by simp [Role629.header,String.append_assoc]]
    try dsimp only
    rw [show splitFirst ("role " ++ (r.name ++ " 'x:")) " " =
      some ("role",r.name ++ " 'x:") from split_first_keyword632 "role" _ (by decide)]
    rfl
  | impl i => exact (notImpl i rfl).elim

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
