import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602
import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Names600

/-! Authored role-name uniqueness separates identical payloads at
different physical positions, not just differently written records. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA1Goal570 (Located)

private def roleNames (rows : List (Located Stmt)) : List String :=
  (rows.filterMap fun row => match row.value with | .role r => some r | _ => none).map Role.name

private theorem named_role_is_in_prefix_names {xs : List (Located Stmt)}
    {i : Nat} {r : Role} (hit : xs[i]?.map Located.value = some (.role r)) :
    r.name ∈ roleNames xs := by
  obtain ⟨row,loc,payload⟩ := Option.map_eq_some_iff.mp hit
  unfold roleNames
  exact List.mem_map.mpr ⟨r,List.mem_filterMap.mpr ⟨row,List.mem_iff_getElem?.mpr ⟨i,loc⟩,
    by simp [payload]⟩,rfl⟩

private theorem same_role_name_pins_index
    {xs : List (Located Stmt)} {a b : Role} (same : a.name = b.name)
    {i j : Nat} (unique : (roleNames xs).Nodup)
    (left : xs[i]?.map Located.value = some (.role a))
    (right : xs[j]?.map Located.value = some (.role b)) : i = j := by
  induction xs generalizing i j with
  | nil => simp at left
  | cons head rest ih =>
    cases head with
    | mk span st =>
      have next : (roleNames rest).Nodup := by cases st <;> simp_all [roleNames]
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem?_cons_zero,Option.map_some] at left
          have tag := Option.some.inj left
          change st = .role a at tag
          subst st
          have nod := (List.nodup_cons.mp (show (a.name :: roleNames rest).Nodup from by
            simpa [roleNames] using unique)).1
          have present := named_role_is_in_prefix_names (xs:=rest) (i:=j) (r:=b) (by simpa using right)
          exact False.elim (nod (same.symm ▸ present))
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.map_some] at right
          have tag := Option.some.inj right
          change st = .role b at tag
          subst st
          have nod := (List.nodup_cons.mp (show (b.name :: roleNames rest).Nodup from by
            simpa [roleNames] using unique)).1
          have present := named_role_is_in_prefix_names (xs:=rest) (i:=i) (r:=a) (by simpa using left)
          exact False.elim (nod (same ▸ present))
        | succ j =>
          exact congrArg Nat.succ (ih next (by simpa using left) (by simpa using right))

theorem two_written_positions_of_same_role_name_agree
    {f : File} (scope : SyntaxScope f) {a b : Role} {i j : Nat}
    (left : atStmt f i = some (.role a)) (right : atStmt f j = some (.role b))
    (name : a.name = b.name) : i = j :=
  same_role_name_pins_index name (S3.scope_imp_has_unique_role_names scope) left right

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
