import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

/-- Uniqueness is of positions, not merely of equal filtered values. -/
private theorem list_filterMap_singleton_at623 {α β : Type} (g : α → Option β)
    (xs : List α) (b : β) :
    xs.filterMap g = [b] ↔
      ∃ i : Nat, (xs[i]? >>= g) = some b ∧
        ∀ j : Nat, j ≠ i → (xs[j]? >>= g) = none := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases ha : g a with
    | none =>
      rw [List.filterMap_cons_none ha, ih]
      constructor
      · rintro ⟨i, hi, huni⟩
        refine ⟨i+1, by simpa, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using ha
        | succ j =>
          exact huni j (fun e => hj (congrArg Nat.succ e))
      · rintro ⟨i, hi, huni⟩
        cases i with
        | zero => simp [ha] at hi
        | succ i =>
          refine ⟨i, by simpa using hi, ?_⟩
          exact fun j hj => huni (j+1) (fun e => hj (Nat.succ.inj e))
    | some y =>
      rw [List.filterMap_cons_some ha]
      simp only [List.cons.injEq,List.filterMap_eq_nil_iff]
      constructor
      · rintro ⟨rfl, ht⟩
        refine ⟨0, by simpa using ha, ?_⟩
        intro j hj
        cases j with
        | zero => contradiction
        | succ j =>
          change (xs[j]? >>= g) = none
          cases h : xs[j]? with
          | none => rfl
          | some x =>
            exact ht x (List.mem_iff_getElem?.mpr ⟨j,h⟩)
      · rintro ⟨i, hi, hu⟩
        have hz : i = 0 := by
          apply Classical.byContradiction
          intro hn
          have hf := hu 0 (Ne.symm hn)
          simp [ha] at hf
        subst i
        refine ⟨by simpa [ha] using hi, ?_⟩
        intro x hx
        obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp hx
        have he : (xs[j]? >>= g) = none := hu (j+1) (Nat.succ_ne_zero _)
        simpa [h] using he

private def writtenRole623 (s : String) : Row → Option Role
  | .role r => if r.name = s then some r else none
  | _ => none

theorem role_lookup_matches_authored_position623 (f : File) (s : String) (r : Role) :
    roleOf f s = some r ↔ UniqueRoleAt f s r := by
  have hf : (fun row : Row =>
      match row with | .role r => if r.name == s then some r else none | _ => none) =
      writtenRole623 s := by funext row; cases row <;> simp [writtenRole623]
  change (match f.filterMap (fun row : Row =>
      match row with | .role r => if r.name == s then some r else none | _ => none) with
      | [rl] => some rl | _ => none) = some r ↔ UniqueRoleAt f s r
  rw [hf]
  have single : (match List.filterMap (writtenRole623 s) f with
                 | [rl] => some rl | _ => none) = some r ↔
        List.filterMap (writtenRole623 s) f = [r] := by
    cases List.filterMap (writtenRole623 s) f with
    | nil => simp
    | cons y ys => cases ys <;> simp
  rw [single, list_filterMap_singleton_at623]
  constructor
  · rintro ⟨i, hi, hu⟩
    cases he : f[i]? with
    | none => simp [he] at hi
    | some row =>
      cases row <;> simp [he, writtenRole623] at hi
      case role r' =>
        obtain ⟨hn,rfl⟩ := hi
        have lt := (List.getElem?_eq_some_iff.mp he).choose
        refine ⟨hn,⟨i,lt⟩,he,?_⟩
        intro ⟨j,jb⟩
        dsimp only
        cases hj : f[j]? with
        | none => trivial
        | some row' =>
          cases row' <;> try trivial
          rename_i t
          intro ht
          apply Fin.ext
          apply Classical.byContradiction
          intro hz
          have hbad := hu j hz
          simp [hj,writtenRole623,ht] at hbad
  · rintro ⟨hn,⟨i,il⟩,hi,hu⟩
    refine ⟨i,by simp [hi,writtenRole623,hn],?_⟩
    intro j hj
    cases he : f[j]? with
    | none => rfl
    | some row =>
      cases row <;> simp [writtenRole623]
      rename_i t
      intro ht
      have jl := (List.getElem?_eq_some_iff.mp he).choose
      have p := hu ⟨j,jl⟩
      dsimp only at p
      rw [he] at p
      exact hj (congrArg Fin.val (p ht))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
