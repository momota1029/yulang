import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileBoundary596

/-! Copied spellings inside a method body are not associated declarations.
The proof uses physical ownership and original byte intervals, not a search
for the RHS token spelling. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located Span quoted)

theorem impl_part_rest_contains_quoted_body_bytes (d : Impl) {p : Part}
    (mem : p ∈ parts (.impl d)) :
    (quoted d.body).utf8ByteSize ≤ p.rest.utf8ByteSize := by
  simp only [parts,List.mem_append] at mem
  rcases mem with wh | out
  · cases hw : d.whereClause with
    | none => simp [hw] at wh
    | some w =>
      simp only [hw,partsOfWhere,List.mem_cons,List.not_mem_nil,or_false] at wh
      rcases wh with h | h | h | h <;> subst p <;>
        simp only [rightBody,String.utf8ByteSize_append] <;> omega
  · cases ho : d.output with
    | none => simp [ho] at out
    | some o =>
      simp only [ho,partsOfOutput,List.mem_cons,List.not_mem_nil,or_false] at out
      rcases out with h | h <;> subst p <;>
        simp only [rightBody,String.utf8ByteSize_append] <;> omega

theorem impl_part_ends_before_body (d : Impl) {p : Part}
    (mem : p ∈ parts (.impl d)) :
    p.lead.utf8ByteSize + p.token.utf8ByteSize ≤
      (implLead d ++ implWherePrefix d ++ implOutPrefix d ++ bodyLead d).utf8ByteSize := by
  have written := congrArg String.utf8ByteSize (part_splits_row (.impl d) p mem)
  have body := impl_part_rest_contains_quoted_body_bytes d mem
  simp only [Stmt.spell,String.utf8ByteSize_append] at written ⊢
  omega

theorem authored_impl_body_bytes {bs : ByteArray} {f : File} {r : Located Stmt} {i : Nat}
    {d : Impl} (dec : decodeOriginalAssociatedFile bs = some f)
    (loc : f.rows[i]? = some r) (shape : r.value = .impl d) :
    let s := d.rhsSpan r.span
    bs.extract s.startByte s.endByte = (quoted d.body).toByteArray := by
  obtain ⟨bytes,sc⟩ := decoded_original_has_exact_text dec
  obtain ⟨l,r',text,st,_⟩ := scope_factors_original_row sc loc
  let pre := implLead d ++ implWherePrefix d ++ implOutPrefix d ++ bodyLead d
  have same : f.text = ((l ++ pre) ++ quoted d.body) ++ r' := by
    simpa only [shape,Stmt.spell,pre,String.append_assoc] using text
  have starts : (l ++ pre).utf8ByteSize = r.span.startByte + pre.utf8ByteSize := by
    simp only [String.utf8ByteSize_append,st]
  simp only [Impl.rhsSpan,spanAt]
  rw [bytes,same,←starts]
  exact extract_token (l ++ pre) (quoted d.body) r'

theorem associated_origin_does_not_overlap_its_impl_body {f : File} {m : Mark}
    {r : Located Stmt} {d : Impl} (orig : SourceOrigin f m)
    (loc : f.rows[m.owner]? = some r) (shape : r.value = .impl d) :
    m.span.endByte ≤ (d.rhsSpan r.span).startByte := by
  obtain ⟨r',p,atRow,mem,mark⟩ := orig
  have same : r' = r := Option.some.inj (atRow.symm.trans loc)
  subst r'
  rw [shape] at mem
  have prior := impl_part_ends_before_body d mem
  rw [mark]
  simp only [markOf,spanAt,Impl.rhsSpan]
  omega

theorem raw_associated_origin_does_not_overlap_its_impl_body {f : File} {m : Mark}
    {r : Located Stmt} {d : Impl} (orig : SourceOrigin f m)
    (loc : f.rows[m.owner]? = some r) (shape : r.value = .impl d) :
    (rawSpanFor m).endByte ≤ (d.rhsSpan r.span).startByte := by
  have authored := associated_origin_does_not_overlap_its_impl_body orig loc shape
  unfold rawSpanFor
  split <;> exact authored


open SurfaceA2Goal594.Actual (rows seedCall parent)

def shadowImpl : Impl :=
  {parent (.outVar "r") (.outVar "r") with body := "雪 shadow 'r Label(out = 'r)"}

def shadowFixture : File :=
  fileOf ((rows (.outVar "r") (.outVar "r") seedCall).map fun row =>
    match row with
    | .impl d => if d.whereClause.isSome then .impl shadowImpl else row
    | _ => row)

def shadowAtSeven : Located Stmt := ⟨⟨267,389⟩,.impl shadowImpl⟩

def shadowRealWhere : Mark :=
  ⟨7,.implDecl,⟨267,389⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨309,317⟩,⟨315,317⟩,"'r"⟩

def shadowCopiedWhere : Mark := {shadowRealWhere with span := ⟨370,372⟩}

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem shadow_source_is_in_scope : SyntaxScope shadowFixture := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide

theorem shadow_real_where_decodes_only_original_associated_token :
    decodeOriginalAssociatedFile shadowFixture.text.toByteArray = some shadowFixture ∧
    decodeOriginalRhs shadowFixture shadowRealWhere = some (.outVar "r") := by
  have file := decodeText_roundtrip shadow_source_is_in_scope
  refine ⟨by simp [decodeOriginalAssociatedFile,string_from_its_own_bytes,file],?_⟩
  have check : checkOrigin shadowFixture shadowRealWhere = true := by decide
  exact (decode_original_rhs_iff shadow_source_is_in_scope).mpr
    ⟨(check_origin_iff_source_when_scoped shadow_source_is_in_scope).mp check,by decide⟩

theorem shadow_copy_has_identical_bytes_but_cannot_own_rhs :
    shadowFixture.text.toByteArray.extract 370 372 = "'r".toByteArray ∧
    ¬ SourceOrigin shadowFixture shadowCopiedWhere := by
  refine ⟨by decide,?_⟩
  intro counterfeit
  have loc : shadowFixture.rows[shadowCopiedWhere.owner]? = some shadowAtSeven := by decide
  have above := associated_origin_does_not_overlap_its_impl_body counterfeit loc rfl
  have math : ¬ (shadowCopiedWhere.span.endByte ≤ (shadowImpl.rhsSpan shadowAtSeven.span).startByte) := by
    decide
  exact math above

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
