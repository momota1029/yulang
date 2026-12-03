import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Names600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Head key listKey labelKey)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Clause Declaration Equation OutputBinder)
open S1 S1.File596

structure LocalGrammar (f : File) (d : Impl) : Prop where
  role : ∃ i r, roleAtName f d.role = some i ∧ RoleAt f d.role i r ∧
    r.method = d.method ∧ r.out = d.output.map Output.name
  head : ∀ n, d.head = .named n → n ∈ enumNames f
  whereRole : ∀ w, d.whereClause = some w →
    ∃ j r, roleAtName f w.role = some j ∧ RoleAt f w.role j r ∧ r.out = some w.outName
  whereHead : ∀ w, d.whereClause = some w → d.head = .list w.inputBinder
  whereClosed : ∀ w n, d.whereClause = some w → w.expected = .named n → n ∈ enumNames f
  associatedClosed : ∀ o n, d.output = some o → o.rhs = .named n → n ∈ enumNames f
  associatedBinder : ∀ o n, d.output = some o → o.rhs = .outVar n →
    ∃ w, d.whereClause = some w ∧ w.expected = .outVar n

theorem grammar_supplies_all_local_names_and_shapes {f : File} {d : Impl}
    (scope : SyntaxScope f) (ok : scopedImpl f d = true) :
    LocalGrammar f d := by
  simp only [scopedImpl,Bool.and_eq_true] at ok
  have wScope (w : Where) (hw : d.whereClause = some w) : scopedWhere f d w = true := by
    simpa only [hw] using ok.1.2
  constructor
  · obtain ⟨r,mem,pr⟩ := List.any_eq_true.mp ok.1.1.1.2
    simp only [Bool.and_eq_true,beq_iff_eq] at pr
    obtain ⟨i,got,source⟩ := written_role_is_lookup_role scope mem pr.1.1
    exact ⟨i,r,got,source,pr.1.2,pr.2⟩
  · intro n eq
    simpa [eq] using ok.1.1.2
  · intro w hw
    have p := wScope w hw
    simp only [scopedWhere,Bool.and_eq_true] at p
    obtain ⟨r,mem,h⟩ := List.any_eq_true.mp p.2
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨i,got,source⟩ := written_role_is_lookup_role scope mem h.1
    exact ⟨i,r,got,source,h.2⟩
  · intro w hw
    have p := wScope w hw
    simp only [scopedWhere,Bool.and_eq_true] at p
    cases hh : d.head with
    | named n => simp [hh] at p
    | list v =>
      have e : w.inputBinder = v := by simpa [hh] using (show (w.inputBinder == v) = true from
        (by
          have a := p.1.1
          rw [hh] at a
          exact (Bool.and_eq_true_iff.mp a).1))
      exact congrArg Head.list e.symm
  · intro w n hw hn
    have p := wScope w hw
    simp only [scopedWhere,Bool.and_eq_true] at p
    cases hh : d.head with
    | named t => simp [hh] at p
    | list v =>
      have e : w.inputBinder = v ∧ n ∈ enumNames f := by simpa [hh,hn,validClosed] using p.1.1
      exact e.2
  · intro o n ho hn
    have p := ok.2
    simp [ho,hn] at p
    exact p.2
  · intro o n ho hn
    have p := ok.2
    cases hw : d.whereClause with
    | none => simp [ho,hn,permittedBinder,hw] at p
    | some w =>
      simp [ho,hn,permittedBinder,hw] at p
      exact ⟨w,rfl,p.2⟩

theorem ordinary_pattern_reads_written_head {f : File} {d : Impl}
    (facts : LocalGrammar f d) (i : Nat) :
    ∃ p, ordinaryPattern f i d.head = some p ∧ WrittenHead f i d.head p := by
  cases hh : d.head with
  | named n =>
    obtain ⟨j,look,atName⟩ := enumAtName_exists_of_written_name (facts.head n hh)
    exact ⟨.app (key j) [],by simp [ordinaryPattern,look],⟨j,atName,rfl⟩⟩
  | list v => exact ⟨.app listKey [.var (key i)],rfl,rfl⟩

theorem literal_pattern_reads_written_piece (f : File) (i : Nat) (t : TypePiece)
    (known : ∀ n, t = .named n → n ∈ enumNames f) :
    ∃ p, literalPattern f i t = some p ∧ WrittenPiece f i t p := by
  cases t with
  | named n =>
    obtain ⟨j,look,atName⟩ := enumAtName_exists_of_written_name (known n rfl)
    exact ⟨.app (key j) [],by simp [literalPattern,look],⟨j,atName,rfl⟩⟩
  | outVar v => exact ⟨.var (key i+1),rfl,rfl⟩

private theorem written_site_from_part {f : File} {i : Nat} {s : Span} {d : Impl}
    (scope : SyntaxScope f) (atRow : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (p : Part) (mem : p ∈ parts (.impl d)) :
    WrittenSite f i s p.site (spanAt s p.lead p.token).startByte p.token := by
  let m := markOf i (⟨s,.impl d⟩ : Located Stmt) p
  have org : SourceOrigin f m := ⟨_,p,atRow,mem,rfl⟩
  exact ⟨m,⟨org,source_origin_reads_original_bytes scope org⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem where_clause_id_is_exact_original_token_start {f : File} {i : Nat}
    {s : Span} {d : Impl} {w : Where} (scope : SyntaxScope f)
    (atRow : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (hw : d.whereClause = some w) :
    WrittenSite f i s .whereClause
      (spanAt s (implLead d) (whereText w)).startByte (whereText w) := by
  let p := (partsOfWhere d w)[0]'(by simp [partsOfWhere])
  have hp : p ∈ parts (.impl d) := by simp [parts,hw,p,partsOfWhere]
  simpa [p,partsOfWhere,whereText,whereCallee,argLead,argText,String.append_assoc] using
    written_site_from_part scope atRow p hp

theorem where_equation_id_is_exact_original_token_start {f : File} {i : Nat}
    {s : Span} {d : Impl} {w : Where} (scope : SyntaxScope f)
    (atRow : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (hw : d.whereClause = some w) :
    WrittenSite f i s .whereRhs (whereOutputSpan d s w).startByte w.expected.spell := by
  let p := (partsOfWhere d w)[3]'(by simp [partsOfWhere])
  have hp : p ∈ parts (.impl d) := by simp [parts,hw,p,partsOfWhere]
  simpa [p,partsOfWhere,whereOutputSpan,whereCallee,argLead,String.append_assoc] using
    written_site_from_part scope atRow p hp

theorem impl_equation_id_is_exact_original_token_start {f : File} {i : Nat}
    {s : Span} {d : Impl} {o : Output} (scope : SyntaxScope f)
    (atRow : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (ho : d.output = some o) :
    WrittenSite f i s .implRhs (outputRhsSpan d s o).startByte o.rhs.spell := by
  let p := (partsOfOutput d o)[1]'(by simp [partsOfOutput])
  have hp : p ∈ parts (.impl d) := by simp [parts,ho,p,partsOfOutput]
  simpa [p,partsOfOutput,outputRhsSpan,String.append_assoc] using
    written_site_from_part scope atRow p hp

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
