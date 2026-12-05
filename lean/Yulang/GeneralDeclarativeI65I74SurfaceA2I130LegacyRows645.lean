import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Components645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

private theorem legacy_in_initial_rows645 (rows : List Row2) (j : Nat)
    (h : j < (rows.takeWhile isLegacyRow).length) :
    ∃ r, rows[j]? = some (.legacy r) := by
  induction rows generalizing j with
  | nil => simp at h
  | cons hrow rest ih =>
    cases hrow with
    | legacy r =>
      cases j with
      | zero => exact ⟨r,rfl⟩
      | succ k =>
        have h' : k < (rest.takeWhile isLegacyRow).length := by
          simpa [List.takeWhile,isLegacyRow] using h
        obtain ⟨v,ev⟩ := ih k h'
        exact ⟨v,ev⟩
    | role r => simp [isLegacyRow] at h
    | impl v => simp [isLegacyRow] at h

theorem producer_impl_is_original645 (f : Source2) (i : Nat) (v : Impl629)
    (pref : i < UpperDoc.legacyLength f)
    (sh : f.shadow.decls[i]? = some (.impl v)) :
    f.rows[i]? = some (.legacy (.impl v)) := by
  obtain ⟨r,row⟩ := legacy_in_initial_rows645 f.rows i pref
  have h : r = .impl v := by
    simpa [Source2.shadow,List.getElem?_map,row] using sh
  exact h ▸ row

theorem legacy_leaf_names_declaring_role645 {f : Source} {seed : String} {scope : Scope}
    {v : LeafOrigin} (h : LeafWritten f seed scope v) : v.impl.role = v.role.name := by
  obtain ⟨_,⟨⟨s,seat,_,atRow⟩,_⟩,impl,role,_,_,_,_⟩ := h
  obtain ⟨_,u,impl',names,_⟩ := seat
  have eq : u = v.impl := by
    rw [atRow,impl] at impl'
    exact (Decl629.impl.inj (Option.some.inj impl')).symm
  exact eq ▸ names.trans role.2.1.symm

/-- A producer leaf's uniquely named role in the legacy solver cannot have
come from a rewritten binary role, because its own original impl is in
the legacy prefix of a canonical multi-source document. The declaring role
need not itself be inside that prefix. -/
theorem producer_leaf_role_is_original645 {f : Source2} {seed : String} {scope : Scope}
    {v : LeafOrigin} (part : MultiHeaderPartition f)
    (pref : v.row < UpperDoc.legacyLength f)
    (src : LeafWritten f.shadow seed scope v) :
    f.rows[v.holder]? = some (.legacy (.role v.role)) := by
  have impl := producer_impl_is_original645 f v.row v.impl pref src.2.2.1
  have role := src.2.2.2.1.1
  have name := legacy_leaf_names_declaring_role645 src
  cases e : f.rows[v.holder]? with
  | none => simp [Source2.shadow,List.getElem?_map,e] at role
  | some row =>
    cases row with
    | legacy d =>
      have hd : d = .role v.role := by
        simpa [Source2.shadow,List.getElem?_map,e] using role
      exact congrArg (fun x => some (Row2.legacy x)) hd
    | role d =>
      have hd : d.declaration = v.role := by
        simpa [Source2.shadow,List.getElem?_map,e] using role
      have no := part.2 v.row v.impl impl v.holder d e
      exact False.elim (no (hd ▸ name.symm))
    | impl d => simp [Source2.shadow,List.getElem?_map,e] at role

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
