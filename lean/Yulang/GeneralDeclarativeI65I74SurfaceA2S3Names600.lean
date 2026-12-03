import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Goal600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Head key listKey labelKey)
open GeneralDeclarationPatterns (Pattern)
open S1 S1.File596

private theorem nodup_names_find_same {α : Type} (name : α → String)
    {xs : List α} (h : (xs.map name).Nodup)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (eq : name a = name b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ax | ha
    · subst a
      rcases List.mem_cons.mp hb with bx | hb
      · exact bx.symm
      · exact False.elim (h.1 (List.mem_map.mpr ⟨b,hb,eq.symm⟩))
    · rcases List.mem_cons.mp hb with bx | hb
      · subst b
        exact False.elim (h.1 (List.mem_map.mpr ⟨a,ha,eq⟩))
      · exact ih h.2 ha hb

theorem scope_imp_has_unique_role_names {f : File} (h : SyntaxScope f) :
    ((roles f).map Role.name).Nodup := by
  unfold SyntaxScope scopeCheck grammarCheck at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.1.2.1

theorem written_statement_is_scoped {f : File} {i : Nat} {row : Located Stmt}
    (h : SyntaxScope f) (atRow : f.rows[i]? = some row) :
    scopedStmt f i row.value = true := by
  unfold SyntaxScope scopeCheck grammarCheck at h
  simp only [Bool.and_eq_true] at h
  have allRows := List.all_eq_true.mp h.2.2
  exact allRows (row,i) (List.mem_zipIdx_iff_getElem?.mpr atRow)

theorem written_impl_is_scoped {f : File} {i : Nat} {s : Span} {d : Impl}
    (h : SyntaxScope f) (atRow : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt)) :
    scopedImpl f d = true := written_statement_is_scoped h atRow

theorem roleAtName_actual {f : File} {n : String} {i : Nat}
    (look : roleAtName f n = some i) :
    ∃ r, RoleAt f n i r ∧ r ∈ roles f := by
  unfold roleAtName at look
  cases h : f.rows.zipIdx.find? (fun x =>
      match x.1.value with | .role r => r.name == n | _ => false) with
  | none =>
    have bad : (none : Option Nat) = some i := (congrArg (Option.map Prod.snd) h).symm.trans look
    cases bad
  | some pair =>
    rcases pair with ⟨row,j⟩
    have jj : j = i := by
      exact Option.some.inj ((congrArg (Option.map Prod.snd) h).symm.trans look)
    subst j
    have atRow := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some h)
    have hit := List.find?_some h
    cases hr : row.value with
    | role r =>
      refine ⟨r,⟨by simp [atStmt,atRow,hr],?_⟩,?_⟩
      · simpa [hr] using hit
      · exact List.mem_filterMap.mpr ⟨row,List.mem_iff_getElem?.mpr ⟨i,atRow⟩,by simp [hr]⟩
    | enum | impl | recursive | call => simp [hr] at hit

theorem roleAtName_exists_of_written_role {f : File} {r : Role}
    (mem : r ∈ roles f) : ∃ i, roleAtName f r.name = some i := by
  obtain ⟨row,hr,tag⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp hr
  have tag' : row.value = .role r := by
    cases h : row.value <;> simp_all
  have pos := (List.mem_zipIdx_iff_getElem? (x := (row,i))).mpr loc
  unfold roleAtName
  have someHit : (f.rows.zipIdx.find? (fun x =>
      match x.1.value with | .role s => s.name == r.name | _ => false)).isSome = true :=
    List.find?_isSome.mpr ⟨(row,i),pos,by simp [tag']⟩
  cases h : f.rows.zipIdx.find? (fun x =>
      match x.1.value with | .role s => s.name == r.name | _ => false) with
  | none => simp [h] at someHit
  | some pair => exact ⟨pair.2,rfl⟩

theorem written_role_is_lookup_role {f : File} {name : String} {r : Role}
    (scope : SyntaxScope f) (mem : r ∈ roles f) (eq : r.name = name) :
    ∃ i, roleAtName f name = some i ∧ RoleAt f name i r := by
  obtain ⟨i,look⟩ := roleAtName_exists_of_written_role mem
  rw [eq] at look
  obtain ⟨s,hr,hs⟩ := roleAtName_actual look
  have eqr : r = s := nodup_names_find_same Role.name
    (scope_imp_has_unique_role_names scope) mem hs (eq.trans hr.2.symm)
  exact ⟨i,look,eqr.symm ▸ hr⟩

theorem enumAtName_actual {f : File} {n : String} {i : Nat}
    (look : enumAtName f n = some i) : EnumAt f n i := by
  unfold enumAtName at look
  cases h : f.rows.zipIdx.find? (fun x =>
      match x.1.value with | .enum name _ => name == n | _ => false) with
  | none =>
    have bad : (none : Option Nat) = some i := (congrArg (Option.map Prod.snd) h).symm.trans look
    cases bad
  | some pair =>
    rcases pair with ⟨row,j⟩
    have jj : j = i := by
      exact Option.some.inj ((congrArg (Option.map Prod.snd) h).symm.trans look)
    subst j
    have atRow := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some h)
    have hit := List.find?_some h
    cases hr : row.value with
    | enum name tag =>
      have names : name = n := by simpa [hr] using hit
      exact ⟨tag,by simp [atStmt,atRow,hr,names]⟩
    | role | impl | recursive | call => simp [hr] at hit

theorem enumAtName_exists_of_written_name {f : File} {n : String}
    (mem : n ∈ enumNames f) : ∃ i, enumAtName f n = some i ∧ EnumAt f n i := by
  obtain ⟨row,hr,tag⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp hr
  have pos := (List.mem_zipIdx_iff_getElem? (x := (row,i))).mpr loc
  have sat : (match row.value with | .enum name _ => name == n | _ => false) = true := by
    cases h : row.value <;> simp_all
  have someHit : (f.rows.zipIdx.find? (fun x =>
      match x.1.value with | .enum name _ => name == n | _ => false)).isSome = true :=
    List.find?_isSome.mpr ⟨(row,i),pos,sat⟩
  cases h : f.rows.zipIdx.find? (fun x =>
      match x.1.value with | .enum name _ => name == n | _ => false) with
  | none => simp [h] at someHit
  | some pair =>
    have look : enumAtName f n = some pair.2 := congrArg (Option.map Prod.snd) h
    exact ⟨pair.2,look,enumAtName_actual look⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
