import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectGoal604

/-! A rigid expected head is the one physical enum declaration at the
written name, not an arbitrary numeric key with the same noun. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open SurfaceA1Goal570 (Located)

private def rowEnumNames (rows : List (Located Stmt)) : List String :=
  rows.filterMap fun r => match r.value with | .enum name _ => some name | _ => none

private theorem written_enum_name_mem {rows : List (Located Stmt)} {i : Nat} {n t : String}
    (here : rows[i]?.map Located.value = some (.enum n t)) :
    n ∈ rowEnumNames rows := by
  obtain ⟨r,atRow,h⟩ := Option.map_eq_some_iff.mp here
  exact List.mem_filterMap.mpr ⟨r,List.mem_iff_getElem?.mpr ⟨i,atRow⟩,by simp [h]⟩

private theorem indexed_enum_name_is_unique {rows : List (Located Stmt)}
    {name leftTag rightTag : String} {i j : Nat}
    (valid : (rowEnumNames rows).Nodup)
    (a : rows[i]?.map Located.value = some (.enum name leftTag))
    (b : rows[j]?.map Located.value = some (.enum name rightTag)) : i = j := by
  induction rows generalizing i j with
  | nil => simp at a
  | cons row tail ih =>
    cases row with
    | mk sp stmt =>
      have tailOk : (rowEnumNames tail).Nodup := by cases stmt <;> simp_all [rowEnumNames]
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem?_cons_zero,Option.map_some] at a
          have tag : stmt = .enum name leftTag := Option.some.inj a
          subst stmt
          have absent := (List.nodup_cons.mp (show (name::rowEnumNames tail).Nodup from by
            simpa [rowEnumNames] using valid)).1
          exact False.elim (absent (written_enum_name_mem (rows:=tail) (i:=j) (t:=rightTag) (by simpa using b)))
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.map_some] at b
          have tag : stmt = .enum name rightTag := Option.some.inj b
          subst stmt
          have absent := (List.nodup_cons.mp (show (name::rowEnumNames tail).Nodup from by
            simpa [rowEnumNames] using valid)).1
          exact False.elim (absent (written_enum_name_mem (rows:=tail) (i:=i) (t:=leftTag) (by simpa using a)))
        | succ j => exact congrArg Nat.succ (ih tailOk (by simpa using a) (by simpa using b))

theorem authored_enum_names_are_unique_in_their_physical_rows
    {f : File} {n a b : String} {i j : Nat}
    (scope : SyntaxScope f) (left : atStmt f i = some (.enum n a))
    (right : atStmt f j = some (.enum n b)) : i = j := by
  have names : (enumNames f).Nodup := by
    unfold SyntaxScope scopeCheck grammarCheck at scope
    simp only [Bool.and_eq_true,decide_eq_true_eq] at scope
    exact scope.2.1.1
  exact indexed_enum_name_is_unique names left right

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
