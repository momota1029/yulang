import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Sibling620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located)

private def enumName (x : Located Stmt) : Option String :=
  match x.value with | .enum n _ => some n | _ => none

private theorem named_positions_unique {xs : List (Located Stmt)} {n : String} {i j : Nat}
    (uniq : (xs.filterMap enumName).Nodup)
    (el : (xs[i]?).bind enumName = some n) (er : (xs[j]?).bind enumName = some n) : i = j := by
  induction xs generalizing i j with
  | nil => simp at el
  | cons a as ih =>
    have only : ∀ k : Nat, enumName a = some n →
        (as[k]?).bind enumName = some n → False := by
      intro k ea em
      obtain ⟨v,loc,yes⟩ := Option.bind_eq_some_iff.mp em
      have mem := List.mem_filterMap.mpr ⟨v,List.mem_of_getElem? loc,yes⟩
      have miss : n ∉ as.filterMap enumName := by
        have base : (n::as.filterMap enumName).Nodup := by simpa [ea] using uniq
        exact (List.nodup_cons.mp base).1
      exact miss mem
    have tail : (as.filterMap enumName).Nodup := by
      cases h : enumName a <;> simp_all
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (only j (by simpa using el) (by simpa using er)).elim
    | succ i =>
      cases j with
      | zero => exact (only i (by simpa using er) (by simpa using el)).elim
      | succ j => exact congrArg Nat.succ (ih tail (by simpa using el) (by simpa using er))

private theorem enum_at_is_exact_name {f : File2} {n : String} {i : Nat} :
    EnumNamedAt f n i ↔ (f.base.rows[i]?).bind enumName = some n := by
  cases h : f.base.rows[i]? with
  | none => simp [EnumNamedAt,atStmt,h]
  | some row => cases tag : row.value <;> simp [EnumNamedAt,atStmt,h,tag,enumName]

theorem canonical_enum_name_has_one_authored_site {b : ByteArray} {f : File2}
    {n : String} {i j : Nat} (hc : Canonical b f) (hi : EnumNamedAt f n i) (hj : EnumNamedAt f n j) :
    i = j := by
  have uniq := hc.2.2
  unfold grammar2 at uniq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at uniq
  exact named_positions_unique uniq.1.1 (enum_at_is_exact_name.mp hi) (enum_at_is_exact_name.mp hj)

private theorem lookup_test_is_enum_at {f : File2} {n : String} {i : Nat} :
    (match atStmt f.base i with | some (.enum v _) => v == n | _ => false) = true ↔
      EnumNamedAt f n i := by
  unfold EnumNamedAt
  cases h : atStmt f.base i with
  | none => simp
  | some r => cases r <;> simp

theorem namedAt_reads_an_authored_enum {f : File2} {n : String} {i : Nat}
    (h : namedAt f n = some i) : EnumNamedAt f n i := by
  unfold namedAt at h
  have check := List.find?_some h
  exact lookup_test_is_enum_at.mp check

theorem canonical_enum_lookup_is_complete {b : ByteArray} {f : File2} {n : String} {i : Nat}
    (hc : Canonical b f) (h : EnumNamedAt f n i) : namedAt f n = some i := by
  have lt : i < f.rows.length := by
    obtain ⟨r,loc,_⟩ := Option.map_eq_some_iff.mp h.choose_spec
    have l := (List.getElem?_eq_some_iff.mp loc).choose
    simpa [File2.base] using l
  cases read : namedAt f n with
  | none =>
    have unexpected := List.find?_eq_none.mp read i (List.mem_range.mpr lt)
    exact False.elim (unexpected (lookup_test_is_enum_at.mpr h))
  | some j =>
    rw [canonical_enum_name_has_one_authored_site hc (namedAt_reads_an_authored_enum read) h]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
