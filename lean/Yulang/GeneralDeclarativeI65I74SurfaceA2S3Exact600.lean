import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Compose600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located key)
open GeneralDeclarations (Declaration Registry Checked)
open S1 S1.File596

private theorem typed_row_key_matches_own_statement {f : File} {i : Nat} {s : Span}
    {d : Impl} {row : TypedRow} (w : WrittenRow f i s d row) :
    row.declaration.id = key i := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,_,h,_⟩⟩ := w
  exact h

private theorem written_row_equal_of_equal_decl {f : File} {i j : Nat}
    {s t : Span} {d e : Impl} {x y : TypedRow}
    (atX : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (atY : f.rows[j]? = some (⟨t,.impl e⟩ : Located Stmt))
    (wx : WrittenRow f i s d x) (wy : WrittenRow f j t e y)
    (eq : x.declaration = y.declaration) : x = y := by
  have sameId := (typed_row_key_matches_own_statement wx).symm.trans
    ((congrArg Declaration.id eq).trans (typed_row_key_matches_own_statement wy))
  have sameOwner : i = j := by simp [key] at sameId; exact sameId
  subst j
  have sameRow := Option.some.inj (atX.symm.trans atY)
  have spanEq := congrArg Located.span sameRow
  cases x
  cases y
  simp only [TypedRow.mk.injEq]
  exact ⟨wx.1.trans wy.1.symm,wx.2.1.trans wy.2.1.symm,
    wx.2.2.1.trans (spanEq.trans wy.2.2.1.symm),eq⟩

theorem exact_tables_determine_each_stamped_declaration {f : File}
    {xs ys : List TypedRow} (a : ExactTable f xs) (b : ExactTable f ys) : xs = ys := by
  have projection := Option.some.inj (a.interface.symm.trans b.interface)
  apply List.ext_getElem?
  intro j
  have rowEq := congrArg (fun l : List Declaration => l[j]?) projection
  rw [List.getElem?_map,List.getElem?_map] at rowEq
  cases ax : xs[j]? with
  | none =>
    cases byy : ys[j]? with
    | none => rfl
    | some y => simp [ax,byy] at rowEq
  | some x =>
    cases byy : ys[j]? with
    | none => simp [ax,byy] at rowEq
    | some y =>
      obtain ⟨i,s,d,loc,_,wx⟩ := a.backward j x ax
      obtain ⟨k,t,e,loc',_,wy⟩ := b.backward j y byy
      have typedEq : x.declaration = y.declaration := by simpa [ax,byy] using rowEq
      exact congrArg some (written_row_equal_of_equal_decl loc loc' wx wy typedEq)

theorem lower_original_iff_exact_typed_table {b : ByteArray} {f : File}
    {rows : List TypedRow} (auth : AuthoredFile b f) :
    lowerOriginal b = some rows ↔ ExactTable f rows := by
  obtain ⟨out,got,exactOut⟩ := unchanged_scoped_s3_original_declaration_lowering_holds b f auth
  constructor
  · intro here
    exact Option.some.inj (got.symm.trans here) ▸ exactOut
  · intro exactRows
    rw [←exact_tables_determine_each_stamped_declaration exactOut exactRows]
    exact got

theorem original_S3_checker_iff_entire_written_table {b : ByteArray} {rows : List TypedRow} :
    checkOriginal b rows = true ↔ ∃ f, AuthoredFile b f ∧ ExactTable f rows := by
  unfold checkOriginal
  rw [beq_iff_eq]
  constructor
  · intro hit
    unfold lowerOriginal at hit
    cases dec : decodeOriginalAssociatedFile b with
    | none => simp [dec] at hit
    | some f =>
      have auth := authoredAssociatedDecoderSound dec
      exact ⟨f,auth,(lower_original_iff_exact_typed_table auth).mp hit⟩
  · rintro ⟨f,auth,exactRows⟩
    exact (lower_original_iff_exact_typed_table auth).mpr exactRows

def registryOf (f : File) (rows : List TypedRow) : Registry :=
  ⟨constructors f,roleCatalogue f,rows.map TypedRow.declaration⟩

theorem exact_S3_table_is_an_independently_checked_registry {f : File} {rows : List TypedRow}
    (ex : ExactTable f rows) : Checked (registryOf f rows) := by
  constructor
  · change ((rows.map TypedRow.declaration).map Declaration.id).Nodup
    rw [List.map_map]
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j li lj same
    have bi : i < rows.length := by simpa using li
    have bj : j < rows.length := by simpa using lj
    have gi : rows[i]? = some (rows[i]'bi) := List.getElem?_eq_some_iff.mpr ⟨bi,rfl⟩
    have gj : rows[j]? = some (rows[j]'bj) := List.getElem?_eq_some_iff.mpr ⟨bj,rfl⟩
    obtain ⟨ii,_,_,_,ri,wi⟩ := ex.backward i _ gi
    obtain ⟨jj,_,_,_,rj,wj⟩ := ex.backward j _ gj
    have xkeys := (typed_row_key_matches_own_statement wi).symm.trans
      ((by simpa using same : (rows[i]'bi).declaration.id = (rows[j]'bj).declaration.id).trans
        (typed_row_key_matches_own_statement wj))
    have own : ii = jj := by simpa [key] using xkeys
    exact ri.trans (own ▸ rj.symm)
  · intro x h
    obtain ⟨row,m,rfl⟩ := List.mem_map.mp h
    exact ex.checked row m

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
